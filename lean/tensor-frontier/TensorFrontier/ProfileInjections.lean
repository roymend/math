import TensorFrontier.ProfilePairs
import Mathlib.Data.Fintype.CardEmbedding

/-! # Retaining injective tuples and reading the remaining weights -/
noncomputable section
open Finset Function
open scoped Classical BigOperators
namespace TensorFrontier.Counting.Play
variable {I J A : Type} {d n m : ℕ} {X Y : Table n m} {S : Finset (Fin d)}
  {e f : Env d n m} {v : A → Point n m}

theorem Records.inj {x y : I → A} (r : Records S e f v x y)
    (h : Same S X Y e f) (hv : Injective v) (hx : Injective x) : Injective y := by
  intro i j t
  obtain ⟨a,ha,u,w⟩ := r i
  obtain ⟨b,hb,p,q⟩ := r j
  have eq := (h.equal ha hb).mpr (by rw [w,q,t])
  rw [u,p] at eq
  exact hx (hv (Option.some.inj eq))

theorem Replies.injections [Fintype A] (r : Replies d X Y v) (hv : Injective v)
    (I : Type) [Fintype I] (a : Same S X Y e f) (size : S.card + Fintype.card I ≤ d) :
    ∃ u : Equiv.Perm (I ↪ A), ∀ x : I ↪ A, ∃ T e' f',
      Same T X Y e' f' ∧ T.card ≤ S.card + Fintype.card I ∧
      Extends S e f T e' f' ∧ Records T e' f' v x (u x) := by
  obtain ⟨u,b⟩ := r.tuples I a size
  have inj (x : I ↪ A) : Injective (u x) := by
    obtain ⟨_,_,_,h,_,_,w⟩ := b x
    exact w.inj h hv x.injective
  let p : (I ↪ A) → (I ↪ A) := fun x => ⟨u x,inj x⟩
  have j : Injective p := by
    intro x y e
    have t : u x = u y := congrArg (fun z : I ↪ A => (z : I → A)) e
    exact Function.Embedding.ext (congrFun (u.injective t))
  exact ⟨Equiv.ofBijective p ⟨j,Finite.injective_iff_surjective.mp j⟩,fun x => b x⟩

variable {x x' : I → Fin n} {y y' : J → Fin m}

theorem read_rows (h : Same S X Y e f) (fresh : S.card < d)
    (l : Records S e f Sum.inl x x') (r : Records S e f Sum.inr y y') :
    ∃ u : Equiv.Perm (Fin n), (∀ i, u (x i) = x' i) ∧
      ∀ a j, X a (y j) = Y (u a) (y' j) := by
  obtain ⟨k,t⟩ := unused fresh
  obtain ⟨u,b⟩ := left X Y d _ _ _ h k
  refine ⟨u,?_,?_⟩
  · intro i
    obtain ⟨j,hj,p,q⟩ := l i
    have ne : j ≠ k := fun z => t (z ▸ hj)
    have eq := (b (x i)).equal (mem_insert_self ..) (mem_insert_of_mem hj)
    simpa [update_of_ne ne,p,q] using eq
  · intro a j
    obtain ⟨i,hi,p,q⟩ := r j
    have ne : i ≠ k := fun z => t (z ▸ hi)
    exact (b a).value (mem_insert_self ..) (mem_insert_of_mem hi)
      (update_self ..) (by rw [update_of_ne ne,p]) (update_self ..) (by rw [update_of_ne ne,q])

theorem read_cols (h : Same S X Y e f) (fresh : S.card < d)
    (l : Records S e f Sum.inl x x') (r : Records S e f Sum.inr y y') :
    ∃ v : Equiv.Perm (Fin m), (∀ j, v (y j) = y' j) ∧
      ∀ i a, X (x i) a = Y (x' i) (v a) := by
  obtain ⟨k,t⟩ := unused fresh
  obtain ⟨u,b⟩ := right X Y d _ _ _ h k
  refine ⟨u,?_,?_⟩
  · intro j
    obtain ⟨i,hi,p,q⟩ := r j
    have ne : i ≠ k := fun z => t (z ▸ hi)
    have eq := (b (y j)).equal (mem_insert_self ..) (mem_insert_of_mem hi)
    simpa [update_of_ne ne,p,q] using eq
  · intro i a
    obtain ⟨j,hj,p,q⟩ := l i
    have ne : j ≠ k := fun z => t (z ▸ hj)
    exact (b a).value (mem_insert_of_mem hj) (mem_insert_self ..)
      (by rw [update_of_ne ne,p]) (update_self ..) (by rw [update_of_ne ne,q]) (update_self ..)

end TensorFrontier.Counting.Play
