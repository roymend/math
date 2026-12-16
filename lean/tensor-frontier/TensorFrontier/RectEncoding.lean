import TensorFrontier.RectDepth
import TensorFrontier.RectSides
import Mathlib.Data.Fintype.Card

/-!
# Counting the restricted orbits

For the first estimate, each support name needs at most one row choice
and a marker for the fixed column block. The symmetric estimate holds
for column permutations. A third encoding works for the full group.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Rectangular

namespace Restriction
open TensorFrontier.Hom.Sym (Name Γ R Expr Term Assign init collect Described ix Fixes moves)
open MvPolynomial
variable {n m d k : ℕ} {F : Type} [Field F]

open _root_.TensorFrontier.Hom.Rectangular.Tree

variable {r : Vertex (Alphabet F n m)} {S : Finset (Vertex (Alphabet F n m))}
    {s : ℕ} {h : Frame r S s}
    {e : Moves n m → Equiv.Perm ↥S}

theorem encode {A : Type} [Fintype A] (u : ∀ p, h.compile.Extends p (e p))
    (v : ↥S) (w : Local k v.val)
    (π : A → Moves n m) (c : A → Name (n+m) → Option (Fin d))
    (t : ∀ a b j, c a j = c b j → ix (lift (π a)) j = ix (lift (π b)) j) :
    (univ.image (fun a => e (π a) v)).card ≤ (d+1)^k := by
  obtain ⟨T,b,z⟩ := w
  let _ : Nonempty ↥S := ⟨v⟩
  let f : A → ↥T → Option (Fin d) := fun a j => c a j.val
  have stable : ∀ a b, f a = f b → e (π a) v = e (π b) v := by
    intro a b eq
    apply Subtype.ext
    rw [h.forced (u _),h.forced (u _)]
    exact z _ _ (fun j m => t _ _ _ (congrFun eq ⟨j,m⟩))
  obtain ⟨g,hg⟩ := (Function.factorsThrough_iff (fun a => e (π a) v) (f := f)).mp
    (fun _ _ => stable _ _)
  rw [hg,← image_image]
  refine card_image_le.trans ((card_le_univ _).trans ?_)
  rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_option,Fintype.card_fin]
  exact Nat.pow_le_pow_right (by omega) b

def rowCode (p : Equiv.Perm (Fin n)) (j : Name (n+m)) : Option (Fin n) :=
  Sum.elim (fun x => some (p x)) (fun _ => none) (finSumFinEquiv.symm j.2)

def colCode (p : Equiv.Perm (Fin m)) (j : Name (n+m)) : Option (Fin m) :=
  Sum.elim (fun _ => none) (fun y => some (p y)) (finSumFinEquiv.symm j.2)

theorem first (u : ∀ p, h.compile.Extends p (e p)) (v : ↥S) (w : Local k v.val) :
    (univ.image (fun a => e (a,1) v)).card ≤ (n+1)^k := by
  apply encode u v w (fun a => (a,1)) rowCode
  rintro a b ⟨i,j⟩ t
  obtain ⟨y,rfl⟩ := (finSumFinEquiv (m := n) (n := m)).surjective j
  simp only [ix,lift_apply]
  simp only [rowCode,Equiv.symm_apply_apply] at t
  cases y with
  | inl z => rw [Sum.map_inl,Sum.map_inl,show a z = b z from Option.some.inj t]
  | inr z => rfl

theorem second (u : ∀ p, h.compile.Extends p (e p)) (v : ↥S) (w : Local k v.val) :
    (univ.image (fun b => e (1,b) v)).card ≤ (m+1)^k := by
  apply encode u v w (fun b => (1,b)) colCode
  rintro a b ⟨i,j⟩ t
  obtain ⟨y,rfl⟩ := (finSumFinEquiv (m := n) (n := m)).surjective j
  simp only [ix,lift_apply]
  simp only [colCode,Equiv.symm_apply_apply] at t
  cases y with
  | inl z => rfl
  | inr z => rw [Sum.map_inr,Sum.map_inr,show a z = b z from Option.some.inj t]

theorem both (u : ∀ p, h.compile.Extends p (e p)) (v : ↥S) (w : Local k v.val) :
    (univ.image (fun a => e a v)).card ≤ (n+m+1)^k := by
  apply encode u v w id (fun a j => some (lift a j.1 j.2))
  exact fun _ _ _ t => Prod.ext rfl (Option.some.inj t)

theorem bounds (a : h.compile.Rigid) (w : ∀ v ∈ S, Local k v) :
    h.compile.Sides ((n+1)^k) ((m+1)^k) ∧ h.compile.Orbits ((n+m+1)^k) := by
  choose e u using fun p => (a p).exists
  refine ⟨⟨e,u,fun v => ?_,fun v => ?_⟩,e,u,fun v => ?_⟩
  · convert first u v (w _ v.property) using 4 <;> first | rfl | (subst_vars;rfl)
  · convert second u v (w _ v.property) using 4 <;> first | rfl | (subst_vars;rfl)
  convert both u v (w _ v.property) using 4 <;> first | rfl | (subst_vars;rfl)

end Restriction

end TensorFrontier.Hom.Rectangular
