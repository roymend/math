import TensorFrontier.Tiny

/-! # Transforming an affine branching program one row at a time -/
noncomputable section
open OAI OAI.Hierarchy OAI.Computability.VPVNP
open Finset MvPolynomial
open scoped Classical BigOperators
namespace TensorFrontier
namespace Build
variable {F σ τ : Type} [Field F] [Fintype τ]
  (y : σ → MvPolynomial τ F) (hy : ∀ i, (y i).totalDegree ≤ 2)
include hy

variable [Fintype σ]

omit [Fintype τ] in
theorem affine_label (a : Affine F σ) :
    (aeval y a.polynomial).totalDegree ≤ 2 := by
  simp only [Affine.polynomial,map_add,aeval_C,map_sum,map_mul,aeval_X]
  apply (totalDegree_add _ _).trans
  apply max_le (by simp)
  apply (totalDegree_finsetSum _ _).trans
  apply Finset.sup_le
  intro i _
  exact (totalDegree_mul _ _).trans (by simpa using hy i)

def storeRows {n : ℕ} (g : Rows F σ n) := Set.range (fun i => aeval y (g.values i))

theorem row_value {n : ℕ} (g : Rows F σ n) (L : List (Fin n × Affine F σ)) :
    Build .abp (storeRows y g) (L.length*(labelCost τ+1))
      (aeval y (L.map fun e => g.values e.1 * e.2.polynomial).sum) := by
  rw [map_list_sum,List.map_map]
  apply Build.list
  intro e
  simp only [Function.comp_apply,map_mul]
  exact label (affine_label y hy _) (given ⟨e.1,rfl⟩)

theorem rows_sub {n t : ℕ} (g : Rows F σ n) {p : MvPolynomial τ F}
    (h : Build .abp (storeRows y g) t p) :
    Build .abp ∅ (g.edgeCount*(labelCost τ+1) + t) p := by
  induction g generalizing t with
  | source =>
    have sub : storeRows y (Rows.source : Rows F σ 1) ⊆ insert 1 ∅ := by
      rintro _ ⟨i,rfl⟩
      simp [Rows.values]
    simpa [Rows.edgeCount] using share (by decide) (unit ∅) (h.mono sub)
  | @snoc n g L ih =>
    let z := aeval y (L.map fun e => g.values e.1 * e.2.polynomial).sum
    have sub : storeRows y (g.snoc L) ⊆ insert z (storeRows y g) := by
      rintro _ ⟨i,rfl⟩
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [Rows.values,Fin.lastCases_last] using Set.mem_insert z (storeRows y g)
      · simp only [Rows.values,Fin.lastCases_castSucc]
        exact Set.mem_insert_of_mem _ (show _ ∈ storeRows y g from ⟨j,rfl⟩)
    rw [Rows.edgeCount,Nat.add_mul,add_assoc]
    exact ih (share (by decide) (row_value y hy g L) (h.mono sub))

theorem abp_sub (g : ABP F σ) :
    Build .abp ∅ (g.rows.edgeCount*(labelCost τ+1)) (aeval y g.polynomial) :=
  rows_sub y hy g.rows (t := 0) (given ⟨g.sink,rfl⟩)

end Build
end TensorFrontier
