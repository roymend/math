import TensorFrontier.ProbabilityMass
import TensorFrontier.OddRank

/-!
# Both assertions of Tomar's Conjecture 10.3

The edge sum uses unordered pairs and the quadratic average uses
ordered pairs. The displayed constant is in terms of the order n.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.OddGraph
open TensorFrontier.Polygon
variable {m d : ℕ} {X : Type*} [MetricSpace X] (x : Vertex m → X)

def formula (n : ℕ) : ℝ := ((n:ℝ)-3)*(n+2:ℝ)^2 / (4*(n+1:ℝ))

theorem formula_eq (m : ℕ) : formula (2*m+1) = target m := by
  unfold formula target
  push_cast
  field_simp
  ring

/-- Only these 2m+1 candidates are needed to certify the inequality. -/
def candidate (k : Vertex m) : Vertex m → ℝ := normalized m (weights m k.val)

theorem candidate_value (hm : 2 ≤ m) (k i : Vertex m) :
    candidate k i = if i = k then 1/(2*m+3:ℝ) else
      ((m:ℝ)+1)/(m*(2*m+3):ℝ) := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  rw [candidate,normalized,weights_mass k.isLt,weights]
  by_cases h : i = k
  · subst i
    simp
    field_simp
  · have h' : i.val ≠ k.val := fun e => h (Fin.ext e)
    simp [h,h']

theorem certificate (hX : CAT0 X) (hm : 2 ≤ m) :
    ∃ k : Vertex m, candidate k ∈ probability m ∧
      complementSum x ≤ formula (2*m+1) * joint x (candidate k) := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  let P := sequence x
  obtain ⟨k,hk,le⟩ := max_m hX (periodic x) hm
  have hw (i : ℕ) : 0 ≤ weights m k i := by
    unfold weights
    split <;> linarith only [hp]
  refine ⟨⟨k,hk⟩,normalized_mem _ hw (by rw [weights_mass hk];positivity),?_⟩
  rw [complementSum,← edge_sum x hm,edges,formula_eq]
  have h : target m * joint x (candidate ⟨k,hk⟩) =
      ((m:ℝ)-1) * (((m:ℝ)+1)*energy P (2*m+1) - 2*row P (2*m+1) (P k)) / (2*(m:ℝ)^2) := by
    change target m * joint x (normalized m (weights m k)) = _
    rw [normalized_value,weights_mass hk,weights_quad _ hk,target]
    unfold P
    field_simp
    ring
  rw [h,le_div_iff₀ (by positivity)]
  unfold P
  linarith only [le]

/-- For a finite cyclic list, the maximum is the ordinary maximum
over probability vectors, attained even on degenerate configurations. -/
theorem metric_maximum (hX : CAT0 X) (hm : 2 ≤ m) :
    ∃ p : Vertex m → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
      (∀ q : Vertex m → ℝ, (∀ i, 0 ≤ q i) → (∑ i, q i) = 1 → joint x q ≤ joint x p) ∧
      complementSum x ≤ formula (2*m+1) * joint x p := by
  obtain ⟨p,⟨pos,total⟩,opt,eq⟩ := maximum x
  refine ⟨p,pos,total,fun q h s => opt q ⟨h,s⟩,?_⟩
  rw [← eq,formula_eq,complementSum,← edge_sum x hm]
  exact conjecture_10_3_metric hX (periodic x) hm

/-- Rank and metric assertions in a single statement. -/
theorem conjecture_10_3 (F : Type*) [Field F] (hd : 2 ≤ d) (hm : 2 ≤ m) :
    tau F m d = formula (2*m+1) ∧
    ∀ (Y : Type*) [MetricSpace Y], CAT0 Y → ∀ p : Fin (2*m+1) → Y,
      (∑ i, ∑ j ∈ univ.filter (fun j => i < j ∧ Adj i j), dist (p i) (p j)) ≤
        formula (2*m+1) * sSup (joint p '' probability m) := by
  constructor
  · rw [formula_eq]; exact conjecture_10_3_rank hd hm
  intro Y ms hY p
  rw [formula_eq,← values_eq,← edge_sum p hm]
  exact conjecture_10_3_metric hY (periodic p) hm

end TensorFrontier.OddGraph
