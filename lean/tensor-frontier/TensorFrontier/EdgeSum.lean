import TensorFrontier.RectangleBound
import TensorFrontier.MassLift

/-!
# Reading the cycle-complement objective from a distance matrix
-/
noncomputable section
open Finset
open scoped Classical
namespace TensorFrontier.OddGraph
open Polygon GraphPrice
variable {F : Type*} [Field F] {m d : ℕ} {X : Type*} [MetricSpace X]

def sequence {X : Type*} (x : Vertex m → X) : Seq X :=
  fun i => x ⟨i%(2*m+1),Nat.mod_lt _ (by omega)⟩

omit [MetricSpace X] in
theorem periodic (x : Vertex m → X) : Period (sequence x) (2*m+1) := by
  intro i
  simp [sequence]

omit [MetricSpace X] in
@[simp] theorem at_fin (x : Vertex m → X) (i : Vertex m) : sequence x i.val = x i := by
  simp [sequence,Nat.mod_eq_of_lt i.isLt]

variable (x : Vertex m → X)

theorem all_pairs :
    energy (sequence x) (2*m+1) / 2 =
      ∑ i, ∑ j ∈ Ioi i, dist (x i) (x j) := by
  unfold energy row
  simp only [← Fin.sum_univ_eq_sum_range,at_fin]
  rw [ordered_sum_eq_twice_upper (fun i j => dist (x i) (x j))
    (fun _ => dist_self _) (fun _ _ => dist_comm _ _)]
  ring

private theorem forward :
    (∑ i : Vertex m, ∑ j : Vertex m, if i.val+1=j.val then dist (x i) (x j) else 0) =
    ∑ i ∈ range (2*m), dist (sequence x i) (sequence x (i+1)) := by
  rw [Fin.sum_univ_castSucc,← Fin.sum_univ_eq_sum_range]
  have e (j : Vertex m) : (Fin.last (2*m)).val+1 ≠ j.val := by simp;omega
  simp only [e,↓reduceIte,sum_const_zero,add_zero]
  apply sum_congr rfl
  intro i _
  have he (j : Vertex m) : i.castSucc.val+1=j.val ↔ i.succ=j := by
    rw [Fin.ext_iff];rfl
  simp only [he,sum_ite_eq,mem_univ,↓reduceIte]
  rw [← at_fin x i.castSucc,← at_fin x i.succ];rfl

private theorem wrap :
    (∑ i : Vertex m, ∑ j : Vertex m,
      if i.val=0 ∧ j.val=2*m then dist (x i) (x j) else 0) =
    dist (sequence x (2*m)) (sequence x (2*m+1)) := by
  have he (i j : Vertex m) : i.val=0 ∧ j.val=2*m ↔ i=0 ∧ j=Fin.last (2*m) := by
    rw [Fin.ext_iff,Fin.ext_iff];rfl
  have h := periodic x 0
  rw [zero_add] at h
  rw [h,dist_comm]
  simp only [he,ite_and,sum_ite_eq',sum_ite_irrel,mem_univ,↓reduceIte,sum_const_zero]
  exact congrArg₂ dist (at_fin x 0).symm (at_fin x (Fin.last _)).symm

theorem edge_sum (hm : 2 ≤ m) :
    edges (sequence x) (2*m+1) =
      ∑ i, ∑ j ∈ univ.filter (fun j => i<j ∧ Adj i j), dist (x i) (x j) := by
  unfold edges length
  rw [all_pairs,sum_range_succ,← forward,← wrap,sub_eq_iff_eq_add]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hi : Ioi i = univ.filter (fun j => i<j) := by ext; simp
  rw [hi,sum_filter,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [Adj,Fin.lt_def]
  split_ifs <;> first | omega | ring

end TensorFrontier.OddGraph
