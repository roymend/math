import TensorFrontier.CheapStar
import TensorFrontier.MedianLower

/-!
# A triangle with m repeated marks at each end of its base

The single auxiliary midpoint can be included for free in the
normalization. Retaining it forces the median certificate in every
extension, including the one supplied by the contraction bound.
-/
noncomputable section
open Finset OAI.LinearAlgebra.SpectralBooks SiteTensor
open scoped BigOperators NNReal Classical
namespace TensorFrontier.Format
open GraphPrice
variable {n d m : ℕ} {F : Type*} [Field F]
variable {X Y : Type} [MetricSpace X] [MetricSpace Y]
variable {D h K M α : ℝ}

def marks {X : Type} (m : ℕ) (A B C : X) : Fin (m+m+1) → X :=
  Fin.cons C (Fin.append (fun _ : Fin m => A) (fun _ : Fin m => B))

def marked {X : Type} (m : ℕ) (A B C O : X) : Old (m+m+1) → X
  | none => O
  | some i => marks m A B C i

variable (m) (A B C O : X)

omit [MetricSpace X] in
theorem marks_mem (i : Fin (m+m+1)) : marks m A B C i ∈ ({A,B,C} : Finset X) := by
  cases i using Fin.cases with
  | zero => simp [marks]
  | succ i =>
    cases i using Fin.addCases <;>
      simp only [marks,Fin.cons_succ,Fin.append_left,Fin.append_right] <;> simp

theorem normalization (P : SpectralPlacementPrices F X)
    (ab : dist A B = D) (ao : dist A O = D/2) (ob : dist O B = D/2)
    (ca : dist C A = K) (cb : dist C B = K) (scale : D + 2*K = 2) :
    P.price (Raw.diagonal _ F (Fin 2)) (marked m A B C O) ≤ 1 := by
  let T := Raw.diagonal (Old (m+m+1)) F (Fin 2)
  have hp (u : X) (hu : u ∈ ({A,B,C} : Finset X)) :
      P.price T (marked m A B C u) ≤ 1 := by
    unfold T
    rw [P.price_binaryDiagonal_eq]
    have hc : univ.image (marked m A B C u) ⊆ {A,B,C} := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      cases i with
      | none => exact hu
      | some i => exact marks_mem m A B C i
    refine (P.diagonal_mono hc).trans ((P.diagonal_triangle_le_half_perimeter A B C).trans ?_)
    rw [dist_comm B C,cb,ab,ca];linarith only [scale]
  have step := P.price_le_of_common_fraction T (marked m A B C A) (marked m A B C O)
    (marked m A B C B) (1/2) (by norm_num) (by
      rintro (_|i)
      · simp only [marked,dist_comm O A,ao,ab];ring
      · simp [marked]) (by
      rintro (_|i)
      · simp only [marked,ob,ab];ring
      · simp [marked])
  exact step.trans (by linarith only [hp A (by simp),hp B (by simp)])

def ai (i : Fin m) : Old (m+m+1) := some (Fin.castAdd m i).succ
def bi (i : Fin m) : Old (m+m+1) := some (Fin.natAdd m i).succ
def ci : Old (m+m+1) := some 0

omit [MetricSpace X] in
@[simp] theorem at_A (i : Fin m) : marked m A B C O (ai m i) = A := by
  simp [marked,ai,marks,Fin.append_left]
omit [MetricSpace X] in
@[simp] theorem at_B (i : Fin m) : marked m A B C O (bi m i) = B := by
  simp only [marked,bi,marks,Fin.cons_succ,Fin.append_right]
omit [MetricSpace X] in
@[simp] theorem at_C : marked m A B C O (ci m) = C := rfl

theorem sum_at (q : Old (m+m+1) → Y) (z : Y)
    (hp : ∀ i j, dist (q i) (q j) = dist (marked m A B C O i) (marked m A B C O j))
    (i : Fin m) :
    ∑ j : Fin (m+m+1), dist z (q (some j)) =
      m*dist z (q (ai m i)) + m*dist z (q (bi m i)) + dist z (q (ci m)) := by
  have hA (u : Fin m) : q (ai m u) = q (ai m i) := dist_eq_zero.mp (by rw [hp];simp)
  have hB (u : Fin m) : q (bi m u) = q (bi m i) := dist_eq_zero.mp (by rw [hp];simp)
  rw [Fin.sum_univ_succ,Fin.sum_univ_add]
  change dist z (q (ci m)) + ((∑ u, dist z (q (ai m u))) + ∑ u, dist z (q (bi m u))) = _
  simp only [hA,hB,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem lower_from_four (P : SpectralPlacementPrices F X) (hm : 0 < m)
    (ab : dist A B = D) (ao : dist A O = D/2) (ob : dist O B = D/2)
    (ca : dist C A = K) (cb : dist C B = K) (co : dist C O = h)
    (hk : K^2 = h^2 + D^2/4) (hd : 0 < D) (scale : D + 2*K = 2)
    (hα : α^2+1/4 = (m:ℝ)^2) :
    α*D+h ≤ sigma F (2*m+1) := by
  rw [two_mul]
  let i : Fin m := ⟨0,hm⟩
  let _ : Nontrivial (Fin (m+m+1)) := ⟨⟨0,⟨1,by omega⟩,by simp⟩⟩
  obtain ⟨Y,mY,q,z,H,hp,bound⟩ := cheap_star P (marked m A B C O)
    ⟨ai m i,bi m i,by rwa [at_A,at_B,ab]⟩
  let := mY
  rw [sum_at m A B C O q z hp i] at bound
  refine le_trans ?_ (bound.trans (mul_le_of_le_one_left (sigma_nonneg F _)
    (normalization m A B C O P ab ao ob ca cb scale)))
  apply median_lower H (q (ai m i)) (q (bi m i)) (q (ci m)) (q none) z
    _ _ _ _ _ _ hk hd (by exact_mod_cast hm) hα
  all_goals rw [hp]; simp only [at_A,at_B,at_C]; assumption

end TensorFrontier.Format
