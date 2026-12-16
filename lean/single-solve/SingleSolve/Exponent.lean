import SingleSolve.Uniform
import Mathlib.RingTheory.Localization.FractionRing

noncomputable section
namespace SingleSolve
open Matrix
variable {F : Type} [Field F] {n k : ℕ}
set_option maxHeartbeats 1300000

abbrev Fr (F : Type) [Field F] (n : ℕ) := FractionRing (P F (Fin n))
abbrev incl (F : Type) [Field F] (n : ℕ) := algebraMap (P F (Fin n)) (Fr F n)
theorem incl_inj (F : Type) [Field F] (n : ℕ) : Function.Injective (incl F n) :=
  IsFractionRing.injective _ _

lemma generic_det (F : Type) [Field F] (n : ℕ) : incl F n (gen F (Fin n)).det ≠ 0 := by
  intro e
  rw [← map_zero (incl F n)] at e
  have eq := congrArg (put (RingHom.id F) (1 : Mat F (Fin n)) (fun _ => 0)) (incl_inj F n e)
  rw [RingHom.map_det,put_gen,det_one,map_zero] at eq
  exact one_ne_zero eq

/-- Correctness for all the coordinates is equivalent to the original system. -/
lemma system_iff (x : Fin n → Fr F n) :
    (∀ i, Correct (incl F n) i (x i)) ↔
    (incl F n).mapMatrix (gen F (Fin n)) *ᵥ x =
      fun i => incl F n (rhs F (Fin n) i) := by
  let A := (incl F n).mapMatrix (gen F (Fin n))
  let b := fun i => incl F n (rhs F (Fin n) i)
  have eq (i : Fin n) : (A.adjugate *ᵥ b) i = incl F n (num (gen F (Fin n)) (rhs F (Fin n)) i) := by
    unfold A b num
    rw [← RingHom.map_adjugate]
    simp [Matrix.mulVec,dotProduct,RingHom.mapMatrix_apply]
  have hn : A.det ≠ 0 := by unfold A; rw [← RingHom.map_det]; exact generic_det F n
  change _ ↔ A *ᵥ x = b
  have ds (i : Fin n) : Correct (incl F n) i (x i) ↔ (A.det • x) i = (A.adjugate *ᵥ b) i := by
    rw [eq,Pi.smul_apply,smul_eq_mul,mul_comm]
    unfold Correct A
    rw [RingHom.map_det]
  simp_rw [ds]
  rw [← funext_iff]
  constructor
  · intro h
    have e := congrArg (fun z => A *ᵥ z) h
    change A *ᵥ (A.det • x) = A *ᵥ (A.adjugate *ᵥ b) at e
    rw [mulVec_smul,mulVec_mulVec,mul_adjugate,smul_mulVec,one_mulVec] at e
    exact smul_right_injective _ hn e
  · intro h
    rw [← h,mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec]

theorem correct_iff_inverse (i : Fin n) (v : Fr F n) :
    Correct (incl F n) i v ↔
      v = (((incl F n).mapMatrix (gen F (Fin n)))⁻¹ *ᵥ
        (fun j => incl F n (rhs F (Fin n) j))) i := by
  let A := (incl F n).mapMatrix (gen F (Fin n))
  let b := fun j => incl F n (rhs F (Fin n) j)
  have ha : IsUnit A.det := by
    unfold A
    rw [← RingHom.map_det,isUnit_iff_ne_zero]
    exact generic_det F n
  have sol : Correct (incl F n) i ((A⁻¹ *ᵥ b) i) := by
    apply (system_iff (A⁻¹ *ᵥ b)).mpr _ i
    change A *ᵥ (A⁻¹ *ᵥ b) = b
    rw [mulVec_mulVec,mul_nonsing_inv A ha,one_mulVec]
  constructor
  · intro h
    exact mul_right_cancel₀ (generic_det F n) (h.trans sol.symm)
  · intro h
    rw [h]; exact sol

abbrev Task := ℕ → ℕ → Prop
abbrev IndexChoice := ∀ n : ℕ, 0 < n → Fin n
def Full (F : Type) [Field F] : Task := fun n k => Solves (incl F n) k
def Coordinate (F : Type) [Field F] (i : IndexChoice) : Task := fun n k =>
  ∀ hn : 0 < n, ∃ T, Run (incl F n '' inputs F (Fin n)) k T ∧
    ∃ v ∈ T, Correct (incl F n) (i n hn) v

def Admits (P : Task) (t : ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∃ k, P n k ∧ (k:ℝ) ≤ C*(n:ℝ)^t
def exponent (P : Task) := sInf {t | Admits P t}

lemma uniform_full (F : Type) [Field F] (h : UniformSolve n k) : Full F n k :=
  specialize h _ (incl_inj F n)
lemma full_one (i : IndexChoice) (h : Full F n k) : Coordinate F i n k := by
  obtain ⟨T,p,g⟩ := h
  exact fun hn => ⟨T,p,g _⟩

theorem coordinate_lower [CharZero F] {i : IndexChoice} (h : Coordinate F i n k) (hn : 6 ≤ n) :
    ((n/3 : ℕ) : ℝ)^((9:ℝ)/4) / 18 ≤ (k:ℝ) := by
  obtain ⟨_,p,v,hv,ok⟩ := h (by omega)
  exact solve_lower hn _ (incl_inj F n) p _ v hv ok

lemma growth {t C : ℝ} (hc : 0 < C)
    (h : ∀ m : ℕ, 2 ≤ m → (m:ℝ)^((9:ℝ)/4) / 18 ≤ C * (3*(m:ℝ))^t) : 9/4 ≤ t := by
  by_contra! he
  let B := 18 * C * (3:ℝ)^t
  have hb : 0 < B := by unfold B; positivity
  have hd : 0 < 9/4-t := by linarith
  obtain ⟨j,hj⟩ := exists_nat_gt (B^((9/4-t)⁻¹))
  let m := j+2
  have hm : 2 ≤ m := by omega
  have hi : B^((9/4-t)⁻¹) < (m:ℝ) := hj.trans_le (by exact_mod_cast (show j ≤ m by omega))
  have lo := Real.rpow_lt_rpow (by positivity) hi hd
  rw [Real.rpow_inv_rpow hb.le hd.ne',Real.rpow_sub (by exact_mod_cast (show 0 < m by omega)),
    lt_div_iff₀ (Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < m by omega)) _)] at lo
  have hu := h m hm
  rw [Real.mul_rpow (by norm_num) (by positivity)] at hu
  unfold B at lo
  linarith

/-- The sandwich also covers field-uniform models allowing additional operations
only insofar as their specialization still gives an ordinary circuit of the same cost. -/
theorem sandwich (F : Type) [Field F] [CharZero F] (i : IndexChoice) (P : Task)
    (upper : ∀ n k, UniformSolve n k → P n k)
    (lower : ∀ n k, 0 < n → P n k → Coordinate F i n k) : exponent P = 9/4 := by
  have hi (ε : ℝ) (he : 0 < ε) : Admits P (9/4+ε) := by
    obtain ⟨C,hc,h⟩ := uniform_upper ε he
    refine ⟨C,hc,fun n hn => ?_⟩
    obtain ⟨k,hk,hb⟩ := h n hn
    exact ⟨k,upper n k hk,hb⟩
  have lo (t : ℝ) (ht : Admits P t) : 9/4 ≤ t := by
    obtain ⟨C,hc,h⟩ := ht
    apply growth hc
    intro m hm
    obtain ⟨k,hk,hb⟩ := h (3*m) (by omega)
    have hh := (coordinate_lower (lower _ _ (by omega) hk) (by omega)).trans hb
    rw [show 3*m/3 = m by omega,Nat.cast_mul] at hh
    norm_num at hh
    exact hh
  apply le_antisymm
  · apply le_of_forall_pos_lt_add
    intro ε he
    have h : exponent P ≤ 9/4+ε/2 :=
      csInf_le (s := {t | Admits P t}) ⟨9/4,lo⟩ (hi _ (half_pos he))
    linarith
  · exact le_csInf ⟨_,hi 1 one_pos⟩ lo

def firstIndex : IndexChoice := fun _ hn => ⟨0,hn⟩

theorem coordinate_exponent (F : Type) [Field F] [CharZero F] (i : IndexChoice) :
    exponent (Coordinate F i) = 9/4 :=
  sandwich F i _ (fun _ _ h => full_one i (uniform_full F h)) (fun _ _ _ h => h)

theorem solve_exponent (F : Type) [Field F] [CharZero F] : exponent (Full F) = 9/4 :=
  sandwich F firstIndex _ (fun _ _ h => uniform_full F h) (fun _ _ _ h => full_one _ h)

theorem uniform_exponent : exponent UniformSolve = 9/4 :=
  sandwich ℚ firstIndex _ (fun _ _ h => h) (fun _ _ _ h => full_one _ (uniform_full ℚ h))
end SingleSolve
end
