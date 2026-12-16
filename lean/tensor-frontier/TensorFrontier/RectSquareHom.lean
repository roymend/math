import TensorFrontier.RectSquareLogic
import TensorFrontier.Pattern

/-!
# Restriction of homomorphisms to the original rectangle

The patterns here have no isolated vertices. Any homomorphism
with nonzero weight must map every vertex to its original side.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Rectangular

namespace Square
open Counting Counting.Play Function
variable {n m d : ℕ} {S : Finset (Fin d)} {X Y : Table n m}
  {e f : Env d n m} {i j : Fin d}

def row (m : ℕ) (i : Fin n) := finSumFinEquiv (Sum.inl i : Point n m)

def col (n : ℕ) (j : Fin m) := finSumFinEquiv (Sum.inr j : Point n m)

theorem original (X : Table n m) (i j) : square X (row m i) (col n j) = X i j := by
  simp [square,row,col,entry]

theorem real_positions (i j) (h : square X i j ≠ 0) :
    (∃ x, row m x = i) ∧ (∃ y, col n y = j) := by
  obtain ⟨u,rfl⟩ := (finSumFinEquiv (m := n) (n := m)).surjective i
  obtain ⟨v,rfl⟩ := (finSumFinEquiv (m := n) (n := m)).surjective j
  rcases u with x|x <;> rcases v with y|y <;> simp [square,entry] at h
  exact ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩

theorem hom (G : Pattern) (X : Table n m) : G.hom (square X) = G.hom X := by
  let lift (a : (G.L → Fin n) × (G.R → Fin m)) := (row m ∘ a.1,col n ∘ a.2)
  have inj : Injective lift := by
    intro a b w
    refine Prod.ext (funext fun i => Sum.inl.inj (β := Fin m) ?_) (funext fun j => Sum.inr.inj (α := Fin n) ?_)
    · exact finSumFinEquiv.injective (congrFun (congrArg Prod.fst w) i)
    exact finSumFinEquiv.injective (congrFun (congrArg Prod.snd w) j)
  let T (a : (G.L → Fin (n+m)) × (G.R → Fin (n+m))) :=
    ∏ e, square X (a.1 (G.left e)) (a.2 (G.right e))
  have active (a) (h : T a ≠ 0) : ∃ b, lift b = a := by
    have ok (e : G.E) := real_positions (X := X) (a.1 (G.left e)) (a.2 (G.right e))
      (fun z => h (prod_eq_zero (mem_univ e) z))
    have l (i) : ∃ x, row m x = a.1 i := by
      obtain ⟨e,rfl⟩ := G.left_surj i
      exact (ok e).1
    have r (j) : ∃ y, col n y = a.2 j := by
      obtain ⟨e,rfl⟩ := G.right_surj j
      exact (ok e).2
    choose x hx using l
    choose y hy using r
    exact ⟨(x,y),Prod.ext (funext hx) (funext hy)⟩
  rw [Pattern.hom,Pattern.hom,← Fintype.sum_prod_type',← Fintype.sum_prod_type']
  have sub : ∑ a ∈ univ.image lift, T a = ∑ a, T a := by
    refine sum_subset (subset_univ _) fun a _ ha => Classical.byContradiction ?_
    intro h
    obtain ⟨b,rfl⟩ := active _ h
    exact ha (mem_image_of_mem _ (mem_univ _))
  rw [sum_image inj.injOn] at sub
  refine sub.symm.trans ?_
  simp [T,lift,original]

end Square

end TensorFrontier.Hom.Rectangular
