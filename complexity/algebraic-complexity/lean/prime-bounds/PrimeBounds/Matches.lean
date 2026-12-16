import PrimeBounds.Layout

/-! # Each wire has opposite ends -/
noncomputable section
open OAI.MatrixMultiplication OAI.LinearAlgebra.SpectralBooks
open OAI.HyperbolicObstruction
open scoped Classical BigOperators Topology RealInnerProductSpace
namespace PrimeBounds
open SiteTensor
namespace Path
open Circuit.Solve
variable {k q : ℕ}
variable {K X Y : Type} [Field K] [MetricSpace X] [MetricSpace Y]
variable {P : SpectralPlacementPrices K X} {Q : SpectralPlacementPrices K Y}

namespace Layout
variable (a : Layout k q X)

theorem antipodal (i : Vertex k) :
    dist (a.old (vertex q i)) (a.old (-vertex q i)) = 2 := by
  rw [a.iso.dist_eq,dist_eq_norm,sub_neg_eq_add,← two_smul ℝ,norm_smul,norm_vertex]
  norm_num

theorem left_wire (i : Vertex k) :
    dist (a.site (leftEnd (order k) (2*i.val))) (a.site (rightEnd (order k) (2*i.val))) = 2 := by
  rw [← numA i, right_here,site_A,numA,dist_comm]
  cases i using Fin.cases with
  | zero => exact a.antipodal 0
  | succ j =>
    rw [show 2*j.succ.val = (order k (B j)).val + 1 by rw [numB,Fin.val_succ]; omega,
      left_succ,site_right]
    exact (a.page j).opposite (norm_vertex _) (by simp [abs_of_pos amp_pos])

theorem right_wire (i : Vertex k) :
    dist (a.site (leftEnd (order k) (2*i.val+1))) (a.site (rightEnd (order k) (2*i.val+1))) = 2 := by
  rw [← numA i,left_succ,site_A,numA]
  cases i using Fin.lastCases with
  | last =>
    rw [Fin.val_last,right_last]
    exact a.antipodal (Fin.last k)
  | cast j =>
    rw [show 2*j.castSucc.val+1 = (order k (B j)).val from rfl,right_here,site_left]
    exact (a.page j).opposite (norm_vertex _) (by simp [abs_of_pos amp_pos])

theorem wires (i : Fin (2*k+1+1)) :
    dist (a.site (leftEnd (order k) i)) (a.site (rightEnd (order k) i)) = 2 := by
  let j : Vertex k := ⟨i.val/2,by omega⟩
  have h : i.val = 2*j.val ∨ i.val = 2*j.val+1 := by dsimp [j]; omega
  rcases h with h|h
  · rw [h,a.left_wire]
  · rw [h,a.right_wire]

end Layout

end Path
end PrimeBounds
