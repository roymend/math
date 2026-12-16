import TensorFrontier.OccurrenceWord
import TensorFrontier.DeterministicParity

/-!
# From bounded occurrence to exactly regular occurrence

The gap promise before regularization uses the fractions 501/1000
and 999/1000 of the equations. The header threshold depends only
on the number of equations and the fixed padding factor.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity

open Hardness
namespace Bounded
variable {B n r : ℕ} (h : Nat.factorial B ∣ r) (P : Bounded B n)

def promise (b : Bool) : Prop :=
  if b then ∃ a, (999/1000)*(n:ℝ) ≤ P.total a
  else ∀ a, P.total a ≤ (501/1000)*(n:ℝ)

theorem copies : Form.count (expanded n) r = 4*r*(n:ℝ) := by
  rw [Form.count,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem preserve (b : Bool) (good : P.promise b) : Gap (P.copy h) b := by
  cases b
  · intro a
    have e := P.sound h a _ good
    refine e.trans_eq ?_
    rw [copies]
    ring
  · obtain ⟨a,ha⟩ := good
    refine ⟨P.constant a,?_⟩
    rw [lower,copies]
    linarith only [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) r)]

def question (B r ℓ : ℕ) (c : ℚ) : Problem (Alphabet B r ℓ) := fun w b =>
  ∃ (n : ℕ) (p : Parameter) (S : Bounded B n), 0 < n ∧
    w = S.padded r ℓ p ∧ low p = (c:ℝ) * (4*r*(n:ℝ)) ∧ S.promise b

theorem map_instance {ℓ : ℕ} {c : ℚ} (w : List (Alphabet B r ℓ)) (b : Bool) (hw : question B r ℓ c w b) :
    Regular r ℓ c (w.map (convert h)) b := by
  obtain ⟨k,p,S,hk,rfl,hp,hs⟩ := hw
  refine ⟨_,p,S.copy h,by positivity,S.compile h p,?_,S.preserve h b hs⟩
  rw [copies,hp]

local instance finiteSource (B r ℓ : ℕ) : Finite (Alphabet B r ℓ) := Fintype.finite inferInstance
local instance finiteRegular (r ℓ : ℕ) : Finite (Letter r ℓ) := Fintype.finite inferInstance

/-- Håstad's bounded occurrence gap in this project's word convention.
The extra parameters r, ℓ and c only specify a fixed padding and header. -/
def HastadInput := ∃ B : ℕ, ∀ r > 0, ∀ (ℓ : ℕ) (c : ℚ),
  0 < c → NPHard (question B r ℓ c)

theorem regularize (pcp : HastadInput) (ℓ : ℕ) (c : ℚ) (hc : 0 < c) :
    ParityHardness ℓ c := by
  obtain ⟨D,hard⟩ := pcp
  intro R
  let k := D.factorial * (R+1)
  have hk : 0 < k := Nat.mul_pos (Nat.factorial_pos D) (Nat.succ_pos _)
  have hbig : R ≤ k := by
    have u : 1 * (R+1) ≤ D.factorial * (R+1) := Nat.mul_le_mul_right (R+1) (Nat.factorial_pos D)
    rw [one_mul] at u
    exact le_trans (Nat.le_succ R) u
  have dvd : D.factorial ∣ k := dvd_mul_right _ _
  exact ⟨k,hbig,hk,(hard k hk ℓ c hc).map (convert dvd) (map_instance dvd)⟩

theorem six_checker (pcp : HastadInput) (wheels : WheelExistence 6)
    (F : Type*) [Field F] (m : Measure) :
    DisjointAnswers (TriangleProblem F m) ∧ NPHard (TriangleProblem F m) ∧
    ∀ g > 0, DisjointAnswers (GirthProblem F m g) ∧ NPHard (GirthProblem F m g) :=
  deterministic (regularize pcp _ _ (by norm_num)) wheels F m

end Bounded

end TensorFrontier.Cubic.Parity
