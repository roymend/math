import TensorFrontier.Copy

/-!
# Exact antipodal price with arbitrary nonzero coefficients
-/

noncomputable section
open OAI OAI.Hierarchy OAI.LinearAlgebra.SpectralBooks
open SiteTensor Finset
open scoped Classical BigOperators NNReal
namespace TensorFrontier.State

variable {E F X : Type} [Fintype E] [Nonempty E] [Field F] [MetricSpace X]
    {q : ℕ}

def FullOn (S : Finset E) (T : (E × Bool → Fin q) → F) : Prop :=
  (∀ y, T y ≠ 0 → ∀ e ∈ S, y (e,false) = y (e,true)) ∧
  ∀ z : E → Fin q, ∃ y, T y ≠ 0 ∧ ∀ e ∈ S, y (e,false) = z e

omit [Fintype E] [Nonempty E] in
theorem FullOn.nonzero {S : Finset E} {T : (E × Bool → Fin q) → F}
    (h : FullOn S T) (hq : 0 < q) : T ≠ 0 := by
  obtain ⟨y,hy,_⟩ := h.2 (fun _ => ⟨0,hq⟩)
  exact fun he => hy (congrFun he y)

omit [Fintype E] [Nonempty E] in
theorem FullOn.fix {S : Finset E} {e : E} (he : e ∉ S)
    {T : (E × Bool → Fin q) → F} (h : FullOn (insert e S) T) (j : Fin q) :
    FullOn S (slice T (e,false) j) := by
  constructor
  · intro y hy f hf
    have hn : T y ≠ 0 := fun hz => hy (by simp [slice, hz])
    exact h.1 y hn f (mem_insert_of_mem hf)
  · intro z
    obtain ⟨y,hy,ey⟩ := h.2 (Function.update z e j)
    have eq := ey e (mem_insert_self ..)
    rw [Function.update_self] at eq
    refine ⟨y,by simpa [slice, eq] using hy,fun f hf => ?_⟩
    simpa only [Function.update_of_ne (show f ≠ e from fun h => he (h ▸ hf))]
      using ey f (mem_insert_of_mem hf)

/-- Opposite sites may have other constraints outside S. -/
theorem all_wires_lower (P : SpectralPlacementPrices F X) (copy : CopyLaw P)
    (x : E × Bool ↪ X) (diam : ∀ e, dist (x (e,false)) (x (e,true)) = 2)
    (hq : 0 < q) (S : Finset E) (T : (E × Bool → Fin q) → F) (h : FullOn S T) :
    (∑ _e ∈ S, 2 * Real.logb 2 q) ≤ P.price (array T) x := by
  induction S using Finset.induction_on generalizing T with
  | empty =>
    rw [sum_empty]
    exact price_nonnegative P x T (h.nonzero hq)
  | insert e S he ih =>
    rw [sum_insert he, add_comm]
    have result := shared_lower P x copy hq T (h.nonzero hq) (e,false) (e,true) (by simp)
      (fun y hy => h.1 y hy e (mem_insert_self ..))
      (fun j => (h.fix he j).nonzero hq) _ (fun j => ih _ (h.fix he j))
    rwa [diam e] at result

theorem orthogonal_injective (G : IncidenceGraph) : Function.Injective G.orthogonalSite := by
  rintro ⟨e,s⟩ ⟨f,t⟩ h
  have h' := congrArg (fun x : EuclideanSpace ℝ (Fin (Fintype.card G.E)) =>
    x (Fintype.equivFin G.E e)) h
  by_cases eq : e = f
  · subst f
    cases s <;> cases t <;> first | rfl | norm_num [IncidenceGraph.orthogonalSite] at h'
  · have hd := (Fintype.equivFin G.E).injective.ne eq
    cases s <;> cases t <;> simp [IncidenceGraph.orthogonalSite,hd] at h'

/-- Saturation of the leg-capacity upper bound, as required by the
rank forcing theorems of *Paths, trees and grids*. -/
theorem full_price (G : IncidenceGraph) [Nonempty G.E]
    (P : HomogeneousFlat F (Fintype.card G.E)) (copy : CopyLaw P.prices)
    (hq : 0 < q) (T : (G.E × Bool → Fin q) → F) (h : FullOn univ T) :
    P.prices.price (array T) G.orthogonalSite = ∑ _ : G.E × Bool, Real.logb 2 q := by
  let x := G.orthogonalSite
  have unit (i : G.E × Bool) : ‖x i‖ = 1 := by
    obtain ⟨e,b⟩ := i
    cases b
    · exact G.orthogonalSite_unit e
    · simpa [x, G.orthogonalSite_antipodal] using G.orthogonalSite_unit e
  apply le_antisymm
  · have up := P.prices.transport (array T) x (fun _ => 0)
    rw [P.prices.collapsed, dist_zero_right] at up
    rw [Real.norm_eq_abs] at up
    apply (le_abs_self _).trans (up.trans _)
    exact sum_le_sum fun i _ => by
      rw [dist_zero_right, unit, one_mul, show Fintype.card ((array T).Leg i) = q from
        Fintype.card_fin q]
  · let y : G.E × Bool ↪ _ := ⟨x,orthogonal_injective G⟩
    have diam (e : G.E) : dist (y (e,false)) (y (e,true)) = 2 := by
      change dist (x (e,false)) (-(x (e,false))) = 2
      rw [dist_eq_norm,sub_neg_eq_add,← two_smul ℝ (x (e,false)),norm_smul,unit]
      norm_num
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ← two_mul]
    exact all_wires_lower P.prices copy y diam hq _ T h

end TensorFrontier.State
