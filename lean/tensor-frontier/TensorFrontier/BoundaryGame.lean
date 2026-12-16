import TensorFrontier.ProfilePairs
import TensorFrontier.Fill

/-!
# Keeping only the variables on the boundary of a subproblem

Each recorded vertex has its own sort. A partial assignment can be
trimmed to at most one variable per visible vertex. Extending it by a
new vertex calls for just one further variable.
-/
noncomputable section
open Finset Function MvPolynomial
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Pattern.Logic
open Counting.Play

variable {P : Pattern} {n d : ℕ} {U W : Finset P.V} {X Y : Counting.Table n n}
  {f g : P.V → Fin n}

def place : P.V → Fin n → Counting.Point n n
  | .inl _, i => .inl i
  | .inr _, i => .inr i

def Paired (d : ℕ) (X Y : Counting.Table n n) (U : Finset P.V)
    (f g : P.V → Fin n) : Prop :=
  ∃ S : Finset (Fin d), ∃ e e', Same S X Y e e' ∧
    ∀ v ∈ U, ∃ i ∈ S, e i = some (place v (f v)) ∧ e' i = some (place v (g v))

theorem Paired.sub (h : Paired d X Y U f g) (le : W ⊆ U) :
    Paired d X Y W f g := by
  obtain ⟨S,e,e',a,b⟩ := h
  exact ⟨S,e,e',a,fun v hv => b v (le hv)⟩

theorem Paired.step (h : Paired d X Y U f g) (size : U.card < d) (x : P.V) :
    ∃ π : Equiv.Perm (Fin n), ∀ i, Paired d X Y (insert x U)
      (update f x i) (update g x (π i)) := by
  obtain ⟨S,e,e',a,b⟩ := h
  choose j t l r using fun v : ↥U => b v.val v.property
  let T := univ.image j
  have le : T ⊆ S := image_subset_iff.mpr fun v _ => t v
  have small : T.card < d := card_image_le.trans_lt (by simpa using size)
  have p : Same T X Y e e' := by
    unfold Same
    funext v
    exact propext (a.test v.val (v.property.trans le))
  obtain ⟨k,hk⟩ := unused small
  have moves : Replies d X Y (place x) := by
    cases x with
    | inl => exact Counting.Play.left X Y d
    | inr => exact Counting.Play.right X Y d
  obtain ⟨π,u⟩ := moves _ _ _ p k
  refine ⟨π,fun i => ⟨_,_,_,u i,fun v hv => ?_⟩⟩
  by_cases z : v = x
  · subst v
    exact ⟨k,mem_insert_self ..,by simp,by simp⟩
  have w : v ∈ U := (mem_insert.mp hv).resolve_left z
  let y : ↥U := ⟨v,w⟩
  have mem : j y ∈ T := mem_image_of_mem j (mem_univ _)
  have ne : j y ≠ k := fun q => hk (q ▸ mem)
  refine ⟨j y,mem_insert_of_mem mem,?_,?_⟩
  · rw [update_of_ne ne,update_of_ne z];exact l y
  · rw [update_of_ne ne,update_of_ne z];exact r y

theorem Paired.weight (h : Paired d X Y U f g) (w : P.E) (l : P.Lend w ∈ U)
    (r : P.Rend w ∈ U) :
    X (f (P.Lend w)) (f (P.Rend w)) = Y (g (P.Lend w)) (g (P.Rend w)) := by
  obtain ⟨S,e,e',a,b⟩ := h
  obtain ⟨i,t,u,v⟩ := b _ l
  obtain ⟨j,p,q,z⟩ := b _ r
  exact a.value t p u q v z

end TensorFrontier.Hom.Pattern.Logic
