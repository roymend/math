import SingleSolve.Cubic
import SingleSolve.Circuit
import SingleSolve.Border
import OAI.LinearAlgebra.SpectralBooks.ExactExponent

noncomputable section
open OAI.LinearAlgebra.SpectralBooks OAI.MatrixMultiplication.Foundation
namespace SingleSolve
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
variable {F I R : Type} [Field F] [CommRing R]

theorem free_fits {S B : Set R} {r : ℕ} (h : Free S r B)
    (φ : R →+* V F I) (hφ : ∀ v ∈ S, Aff (φ v)) :
    ∃ G : List (Gen F I), G.length = r ∧ ∀ v ∈ B, Fits G (φ v) := by
  induction h with
  | nil => exact ⟨[],rfl,fun v hv => fits_aff (hφ v hv)⟩
  | add _ hx hy ih =>
    obtain ⟨G,e,h⟩ := ih
    refine ⟨G,e,?_⟩
    rintro _ (rfl|hv)
    · rw [map_add]; exact fits_add (h _ hx) (h _ hy)
    · exact h _ hv
  | sub _ hx hy ih =>
    obtain ⟨G,e,h⟩ := ih
    refine ⟨G,e,?_⟩
    rintro _ (rfl|hv)
    · rw [map_sub, sub_eq_add_neg]; exact fits_add (h _ hx) (fits_neg (h _ hy))
    · exact h _ hv
  | mul _ hx hy ih =>
    obtain ⟨G,e,h⟩ := ih
    obtain ⟨g,hg⟩ := fits_mul (h _ hx) (h _ hy)
    refine ⟨g::G,by simp [e],?_⟩
    rintro _ (rfl|hv)
    · rw [map_mul]; exact hg
    · exact fits_push g (h _ hv)
  | pad _ ih =>
    obtain ⟨G,e,h⟩ := ih
    exact ⟨⟨0,0,lin_zero,lin_zero⟩::G,by simp [e],fun _ hv => fits_push _ (h _ hv)⟩

theorem free_rank {S B : Set R} {r : ℕ} (h : Free S r B)
    (φ : R →+* V F I) (hφ : ∀ v ∈ S, Aff (φ v)) {q : R} (hq : q ∈ B) :
    (top (φ q)).RankAtMost (6*r) := by
  obtain ⟨G,e,g⟩ := free_fits h φ hφ
  rw [← e]
  exact rank_fits (g _ hq)

abbrev Idx (m : ℕ) := Fin m × Fin m

theorem extraction [CharZero F] {m s : ℕ}
    {S B : Set R} (h : Free S (3*s) B) {q : R} (hq : q ∈ B)
    (T : Tensor (Polynomial F) (Idx m) (Idx m) (Idx m))
    (hz : atParam T 0 = matrixTensor F m m m)
    (ht : ∀ t : F, t ≠ 0 → ∃ (φ : R →+* V F (Idx m)) (u : F),
      (∀ v ∈ S, Aff (φ v)) ∧ atParam T t = fun x y z => u * top (φ q) x y z) :
    GeometricBorderRankAtMost (matrixTensor F m m m) (18*s) := by
  rw [← hz]
  apply border_of_family
  intro t hn
  obtain ⟨φ,u,ha,e⟩ := ht t hn
  rw [e,show 18*s = 6*(3*s) by omega]
  exact (free_rank h φ ha hq).scale u
end SingleSolve
