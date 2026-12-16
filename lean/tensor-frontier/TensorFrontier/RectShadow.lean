import TensorFrontier.RectPresentations
import TensorFrontier.OneName

/-!
# Simulation of rectangular evaluations by square expressions

The square of order n+m has one live block. A pair of rectangular
permutations acts on the two blocks of indices of the square,
using the same permutation on the two copies of each original sort.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Rectangular

namespace Restriction
open TensorFrontier.Hom.Sym (Name Γ R Expr Term Assign init collect Described ix Fixes moves)
open MvPolynomial
variable {n m d k : ℕ} {F : Type} [Field F]

def lift : Moves n m →* Γ (n+m) where
  toFun p _ := finSumFinEquiv.symm.trans ((Equiv.sumCongr p.1 p.2).trans finSumFinEquiv)
  map_one' := by
    funext b
    apply Equiv.ext
    intro j
    obtain ⟨x,rfl⟩ := (finSumFinEquiv (m := n) (n := m)).surjective j
    cases x <;> simp
  map_mul' p q := by
    funext b
    apply Equiv.ext
    intro j
    obtain ⟨x,rfl⟩ := (finSumFinEquiv (m := n) (n := m)).surjective j
    cases x <;> simp

theorem lift_apply (p : Moves n m) (b : Bool) (i : Counting.Point n m) :
    lift p b (finSumFinEquiv i) = finSumFinEquiv (Sum.map p.1 p.2 i) := by
  change finSumFinEquiv (Equiv.sumCongr p.1 p.2 (finSumFinEquiv.symm (finSumFinEquiv i))) = _
  rw [Equiv.symm_apply_apply]
  rfl

def live (n m : ℕ) : Name (n+m) → Prop
  | (false,i) => ∃ a, Square.row m a = i
  | (true,j) => ∃ b, Square.col n b = j

def pack (U : Finset (Fin n)) (V : Finset (Fin m)) : Finset (Name (n+m)) :=
  U.image (fun i => (false,Square.row m i)) ∪ V.image (fun j => (true,Square.col n j))

def Active (n m : ℕ) (S : Finset (Name (n+m))) := ∀ i ∈ S, live n m i

theorem real_pack (U : Finset (Fin n)) (V : Finset (Fin m)) : Active n m (pack U V) := by
  intro i hi
  rcases mem_union.mp hi with h|h <;>
    obtain ⟨j,_,rfl⟩ := mem_image.mp h <;> exact ⟨j,rfl⟩

theorem pack_bound (U : Finset (Fin n)) (V : Finset (Fin m)) :
    (pack U V).card ≤ U.card + V.card :=
  (card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le)

theorem pack_fixes (U : Finset (Fin n)) (V : Finset (Fin m)) (p : Moves n m)
    (h : Fixes (pack U V) (lift p)) :
    (∀ i ∈ U, p.1 i = i) ∧ ∀ j ∈ V, p.2 j = j := by
  constructor
  · intro i hi
    have t := congrArg Prod.snd (h _ (mem_union_left _
      (mem_image_of_mem (fun i => (false,Square.row m i)) hi)))
    simp only [ix,Square.row,lift_apply] at t
    exact Sum.inl.inj (finSumFinEquiv.injective t)
  intro j hj
  have t := congrArg Prod.snd (h _ (mem_union_right _
    (mem_image_of_mem (fun j => (true,Square.col n j)) hj)))
  simp only [ix,Square.col,lift_apply] at t
  exact Sum.inr.inj (finSumFinEquiv.injective t)

variable [CharZero F]

def shadow (n m : ℕ) (F : Type) [Field F] [CharZero F] :
    R F (n+m) →ₐ[F] Value n m F where
  toFun q := fun X => read F (Square.square X) q
  map_zero' := by ext;simp
  map_one' := by ext;simp
  map_add' := by intro a b;ext;simp
  map_mul' := by intro a b;ext;simp
  commutes' := by
    intro a
    funext X
    change read F _ (C a) = a
    simp [read]

theorem shadow_C (n m : ℕ) (c : F) : shadow n m F (C c) = fun _ => c := by
  funext X
  simp [shadow,read]

theorem shadow_X (i : Fin (n+m)) (j : Fin (n+m)) (X : Counting.Table n m) :
    shadow n m F (MvPolynomial.X (i,j)) X = (Square.square X i j : F) :=
  by simp [shadow,read]

theorem permute (p : Moves n m) (X : Counting.Table n m) (i j) :
    Square.square X (lift p false i) (lift p true j) =
      Square.square (fun a b => X (p.1 a) (p.2 b)) i j := by
  obtain ⟨u,rfl⟩ := (finSumFinEquiv (m := n) (n := m)).surjective i
  obtain ⟨v,rfl⟩ := (finSumFinEquiv (m := n) (n := m)).surjective j
  rw [lift_apply,lift_apply]
  cases u <;> cases v <;> simp [Square.square,Square.entry]

theorem shadow_move (p : Moves n m) (q : R F (n+m)) :
    shadow n m F ((moves F _).move (lift p) q) = move p (shadow n m F q) := by
  funext X
  change read F (Square.square X) (rename (Sym.atCell (lift p)) q) =
    read F (Square.square (fun a b => X (p.1 a) (p.2 b))) q
  simp [read,eval_rename,Function.comp_def,Sym.atCell,permute]

end Restriction

end TensorFrontier.Hom.Rectangular
