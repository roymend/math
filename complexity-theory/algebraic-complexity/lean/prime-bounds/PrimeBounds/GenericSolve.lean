import PrimeBounds.SolveBound
/-!
# Generic invertible input and the ordinary rational circuit model
-/
noncomputable section
open scoped Classical BigOperators
open MvPolynomial
namespace PrimeBounds
namespace Circuit
variable {K I F : Type} [Field K] [Field F]

namespace Solve
open Circuit

variable {N : Type} [Fintype N] [DecidableEq N]

theorem system_unit (K N : Type) [Field K] [Fintype N] [DecidableEq N] :
    IsUnit (mat K N).det := by
  let g : Matrix N N (MvPolynomial (Data N) K) :=
    Matrix.of fun i j => MvPolynomial.X (.inl (i,j))
  let e := MvPolynomial.eval (Sum.elim
    (fun x : N × N => (1 : Matrix N N K) x.1 x.2) (fun _ : N => 0))
  have h : e.mapMatrix g = 1 := by ext; simp [e,g]
  have hg : g.det ≠ 0 := by
    intro he
    have hw := e.map_det g
    rw [he,map_zero,h,Matrix.det_one] at hw
    exact zero_ne_one hw
  change IsUnit ((embed K (Data N)).mapMatrix g).det
  rw [← RingHom.map_det]
  exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ embed_inj).mpr hg)

def solution (K N : Type) [Field K] [Fintype N] [DecidableEq N] :=
  ((mat K N)⁻¹).mulVec (rhs K N)

theorem solves_solution (K N : Type) [Field K] [Fintype N] [DecidableEq N] :
    Solves (solution K N) := by
  have h : (mat K N).mulVec (solution K N) = rhs K N := by
    rw [solution,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (system_unit ..),Matrix.one_mulVec]
  exact fun i => congrFun h i

theorem unique_solution {x : N → FieldOf K N} (h : Solves x) : x = solution K N := by
  have he : (mat K N).mulVec x = rhs K N := funext h
  rw [solution,← he,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (system_unit ..),Matrix.one_mulVec]

end Solve

/-- Enlarging the free inputs and linear scalars cannot increase the cost. -/
theorem Run.enlarge {C D S U T : Set F} {s : ℕ} (h : Run C S s T)
    (hc : C ⊆ D) (hs : S ⊆ U) : ∃ W, Run D U s W ∧ T ⊆ W := by
  induction h with
  | start => exact ⟨U,.start,hs⟩
  | lin _ ha hx hy ih =>
    obtain ⟨W,r,hw⟩ := ih
    exact ⟨_,r.lin (hc ha) (hw hx) (hw hy),Set.insert_subset_insert hw⟩
  | mul _ hx hy ih =>
    obtain ⟨W,r,hw⟩ := ih
    exact ⟨_,r.mul (hw hx) (hw hy),Set.insert_subset_insert hw⟩
  | div _ hx hy hn ih =>
    obtain ⟨W,r,hw⟩ := ih
    exact ⟨_,r.div (hw hx) (hw hy) hn,Set.insert_subset_insert hw⟩

theorem Run.with_free_constants {T : Set (RF K I)} {s : ℕ}
    (r : Run (constants K I) (initial (constants K I)) s T) :
    ∃ U, Run (still K I) (Solve.start K I) s U ∧ T ⊆ U := by
  have h : constants K I ⊆ still K I := by
    rintro _ ⟨a,rfl⟩
    exact val_still a
  exact r.enlarge h (Set.union_subset_union h (Set.Subset.rfl))

end Circuit
end PrimeBounds
