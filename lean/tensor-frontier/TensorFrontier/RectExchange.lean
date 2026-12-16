import TensorFrontier.RectLiveSum

/-! # Available live indices form a single orbit -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Rectangular

namespace Restriction
open TensorFrontier.Hom.Sym (Name Γ R Expr Term Assign init collect Described ix Fixes moves)
open MvPolynomial
variable {n m d k : ℕ} {F : Type} [Field F]
variable {i : Name (n+m)} {U V S T : Finset (Name (n+m))} {p : Moves n m}
  {x y : R F (n+m)} {u v : Value n m F} {f : Term F (n+m)}

theorem row_move (p : Moves n m) (x : Fin n) :
    ix (lift p) (false,Square.row m x) = (false,Square.row m (p.1 x)) := by
  unfold ix Square.row
  rw [lift_apply]
  rfl

theorem col_move (p : Moves n m) (x : Fin m) :
    ix (lift p) (true,Square.col n x) = (true,Square.col n (p.2 x)) := by
  unfold ix Square.col
  rw [lift_apply]
  rfl

theorem exchange (a : Active n m S) (h : live n m i) (o : i ∉ S)
    {z : Fin (n+m)} (hz : z ∈ choices n m S i) :
    ∃ p : Moves n m, Fixes S (lift p) ∧ ix (lift p) i = (i.1,z) := by
  obtain ⟨b,l⟩ := choices_mem.mp hz
  obtain ⟨_|_,x⟩ := i
  · obtain ⟨u,rfl⟩ := h
    obtain ⟨v,rfl⟩ := l
    let p : Moves n m := (Equiv.swap u v,1)
    refine ⟨p,?_,by rw [row_move];simp [p]⟩
    rintro ⟨_|_,y⟩ hy
    · obtain ⟨w,rfl⟩ := a _ hy
      have j : w ≠ u := by rintro rfl;exact o hy
      have k : w ≠ v := by rintro rfl;exact b hy
      rw [row_move]
      simp [p,Equiv.swap_apply_of_ne_of_ne j k]
    obtain ⟨w,rfl⟩ := a _ hy
    exact col_move p w
  obtain ⟨u,rfl⟩ := h
  obtain ⟨v,rfl⟩ := l
  let p : Moves n m := (1,Equiv.swap u v)
  refine ⟨p,?_,by rw [col_move];simp [p]⟩
  rintro ⟨_|_,y⟩ hy
  · obtain ⟨w,rfl⟩ := a _ hy
    exact row_move p w
  obtain ⟨w,rfl⟩ := a _ hy
  have j : w ≠ u := by rintro rfl;exact o hy
  have k : w ≠ v := by rintro rfl;exact b hy
  rw [col_move]
  simp [p,Equiv.swap_apply_of_ne_of_ne j k]

variable [CharZero F]

theorem changed (h : Expr .circuit k (insert i S) f) (out : i ∉ S)
    {z : Fin (n+m)} (a : Fixes S (lift p)) (t : ix (lift p) i = (i.1,z)) :
    shadow n m F (f (Function.update (init _) i z)) =
      move p (shadow n m F (f (init _))) := by
  rw [← shadow_move,← h.equivariant]
  apply congrArg (shadow n m F)
  apply h.local_eq
  intro j hj
  rcases mem_insert.mp hj with rfl|l
  · rw [Function.update_self]
    exact (congrArg Prod.snd t).symm
  rw [Function.update_of_ne (ne_of_mem_of_not_mem l out)]
  exact (congrArg Prod.snd (a j l)).symm

end Restriction

end TensorFrontier.Hom.Rectangular
