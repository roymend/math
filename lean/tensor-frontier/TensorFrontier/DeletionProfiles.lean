import TensorFrontier.DeletionSum
import TensorFrontier.CoverLogic

/-! # Two spare variables suffice to compare all available row products -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj.Saturated

open Function Cover Counting.Play
section
variable {n m d : ℕ} {X Y : Counting.Table n m} {U : Finset (Fin n)} {V : Finset (Fin m)}
  {S : Finset (Fin d)} {e f : Counting.Env d n m}
  {x x' : ↥U ↪ Fin n} {y y' : ↥V ↪ Fin m}

theorem row_pairs (h : Same S X Y e f) (fresh : S.card+1 < d)
    (l : Records S e f Sum.inl x x') (r : Records S e f Sum.inr y y') :
    ∃ u : Equiv.Perm (Fin n), (∀ i, u (x i) = x' i) ∧
      ∀ a, ∃ v : Equiv.Perm (Fin m), (∀ j, v (y j) = y' j) ∧
        ∀ b, X a b = Y (u a) (v b) := by
  obtain ⟨k,t⟩ := Counting.Play.unused (by omega : S.card < d)
  obtain ⟨u,b⟩ := left X Y d _ _ _ h k
  refine ⟨u,?_,?_⟩
  · intro i
    obtain ⟨j,hj,p,q⟩ := l i
    have ne : j ≠ k := fun z => t (z ▸ hj)
    have eq := (b (x i)).equal (mem_insert_self ..) (mem_insert_of_mem hj)
    simpa [update_of_ne ne,p,q] using eq
  intro a
  have s : Records (insert k S) (update e k (some (.inl a)))
      (update f k (some (.inl (u a)))) Sum.inl (fun _ : Unit => a) (fun _ => u a) :=
    fun _ => ⟨k,mem_insert_self ..,update_self ..,update_self ..⟩
  obtain ⟨v,w,z⟩ := read_cols (b a) (by rwa [card_insert_of_notMem t]) s
    (r.larger (later k t _ _))
  exact ⟨v,w,z ()⟩

theorem move_range {I A : Type} (g g' : I ↪ A) (u : Equiv.Perm A)
    (h : ∀ i, u (g i) = g' i) (a : A) : u a ∈ Set.range g' ↔ a ∈ Set.range g := by
  constructor
  · rintro ⟨i,t⟩
    exact ⟨i,u.injective ((h i).trans t)⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,(h i).symm⟩

end

variable {I J : Type} [Fintype I] [Fintype J] {U : Finset I} {V : Finset J}
  {x x' : ↥U ↪ I} {y y' : ↥V ↪ J} {X Y : I → J → ℚ}

omit [Fintype I] in
theorem dense_same (u : Equiv.Perm (I)) (a : ∀ i, u (x i) = x' i)
    (b : ∀ i, ∃ v : Equiv.Perm (J), (∀ j, v (y j) = y' j) ∧ ∀ z, X i z = Y (u i) (v z))
    (i : I) (t) :
    dense X U V x y i t = dense Y U V x' y' (u i) t := by
  obtain ⟨v,e,f⟩ := b i
  have fixed (j) : X i (y j) = Y (u i) (y' j) := by rw [f,e]
  simp only [dense,weights,move_range x x' u a,fixed]
  congr 1
  · split_ifs
    · rfl
    exact prod_congr rfl fun _ _ => by split_ifs <;> rfl
  unfold fullRow
  exact Fintype.prod_equiv v _ _ fun z => by
    simp only [move_range y y' v e,f]

theorem branch_match (M : I → J → Bool)
    (u : Equiv.Perm I) (a : ∀ i, u (x i) = x' i)
    (b : ∀ i, ∃ v : Equiv.Perm J, (∀ j, v (y j) = y' j) ∧ ∀ z, X i z = Y (u i) (v z))
    (v : Equiv.Perm J) (c : ∀ j, v (y j) = y' j) (g : ∀ i z, X (x i) z = Y (x' i) (v z)) :
    branch M X U V x y = branch M Y U V x' y' := by
  let p : Equiv.Perm (Rest U ↪ I) :=
    ⟨shift u,shift u.symm,shift_cancel u,shift_cancel u.symm⟩
  have rows : placement (kind M U V) (dense X U V x y) =
      placement (kind M U V) (dense Y U V x' y') :=
    Fintype.sum_equiv p _ _ fun z => prod_congr rfl fun i _ => dense_same u a b (z i) _
  unfold branch
  rw [rows,reweight (flip X) (flip Y) _ y y' x x' v c (fun j i => g i j)]
  simp only [middle,g,c]

end TensorFrontier.Hom.Inj.Saturated
