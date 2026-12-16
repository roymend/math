import TensorFrontier.Serial
import TensorFrontier.Positions
import TensorFrontier.Padding

/-!
# The quadratic substitutions

Each position is a base color with local sign bits and an extra label.
For a pair of positions we allow inactivity or one wire. At each end
we write either a scalar or one table variable.
-/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom

open Net
namespace Kit
variable (D : Kit)
open MvPolynomial
variable {K : Type} [Field K] {P : Pattern}
variable (d : ℕ) (w : D.Hist) (t : D.Tags → K) (ξ : K)

def permitted (l r : D.Pos) (o : Option D.S.E) :=
  D.S.allowed (D.role l.1.1) o ∧ D.S.allowed (D.role r.1.1) o

def piece (l r : D.Pos) (o : Option D.S.E) : MvPolynomial D.Table K :=
  if D.permitted l r o then
    C (t ((l.1.1,l.2),(r.1.1,r.2)) * ξ ^ D.toll d w l.1.1 r.1.1 o *
      (sign K (D.role l.1.1) o l.1.2 * sign K (D.role r.1.1) o r.1.2)) *
      (D.emit K w l.1.1 o * D.emit K w r.1.1 o)
  else 0

def entry (l r : D.Pos) := ∑ o, D.piece d w t ξ l r o

theorem entry_degree (l r : D.Pos) : (D.entry d w t ξ l r).totalDegree ≤ 2 := by
  apply (totalDegree_finsetSum _ _).trans
  apply Finset.sup_le
  intro o _
  unfold piece
  split
  · apply (totalDegree_mul _ _).trans
    rw [totalDegree_C,zero_add]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add (D.emit_degree K w _ _)
      (D.emit_degree K w _ _))
  · simp

variable {n : ℕ} (f : D.Pos ↪ Fin n)

def matrix := Pattern.pad f (D.entry d w t ξ)

theorem matrix_degree (l r : Fin n) : (D.matrix d w t ξ f l r).totalDegree ≤ 2 := by
  unfold matrix Pattern.pad
  split
  · exact D.entry_degree d w t ξ _ _
  · simp

def term (j : P.V → D.Pos) (a : D.S.Act P) :=
  ∏ i, D.piece d w t ξ (j (.inl (P.left i))) (j (.inr (P.right i))) (a i)

theorem expand (P : Pattern) :
    P.hom (D.matrix d w t ξ f) =
    ∑ x : P.V → D.Base, ∑ a, ∑ z, ∑ y, D.term d w t ξ (D.place x z y) a := by
  rw [matrix,Pattern.hom_pad,Pattern.hom_vertices,D.position_sum]
  apply sum_congr rfl
  intro x _
  rw [sum_comm (s := univ) (t := (univ : Finset (D.Bits x)))
    (f := fun a z => ∑ y, D.term d w t ξ (D.place x z y) a)]
  apply sum_congr rfl
  intro z _
  rw [sum_comm (s := univ) (t := (univ : Finset (P.V → Fin D.extra)))
    (f := fun a y => D.term d w t ξ (D.place x z y) a)]
  apply sum_congr rfl
  intro y _
  simp only [entry,term,Fintype.prod_sum]

end Kit
end TensorFrontier.Hom
