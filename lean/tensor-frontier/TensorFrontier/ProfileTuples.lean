import TensorFrontier.ProfileExtension

/-!
# Matching entire tuples of distinguished vertices

The bijection chosen for each new coordinate may depend on the old
choices. The resulting triangular map is still a permutation of all
tuples. A record states which variables hold each pair of coordinates.
-/
noncomputable section
open Finset Function
open scoped Classical BigOperators
namespace TensorFrontier.Counting.Play

variable {I A : Type} {d n m : ℕ} {X Y : Table n m} {S T U : Finset (Fin d)}
  {e f e' f' e'' f'' : Env d n m} {v : A → Point n m} {x y : I → A}

def Extends (S : Finset (Fin d)) (e f : Env d n m)
    (T : Finset (Fin d)) (e' f' : Env d n m) :=
  ∀ j ∈ S, j ∈ T ∧ e' j = e j ∧ f' j = f j

def Records (S : Finset (Fin d)) (e f : Env d n m) (v : A → Point n m)
    (x y : I → A) :=
  ∀ i, ∃ j ∈ S, e j = some (v (x i)) ∧ f j = some (v (y i))

theorem Records.larger (r : Records S e f v x y) (a : Extends S e f T e' f') :
    Records T e' f' v x y := by
  intro i
  obtain ⟨j,hj,u,w⟩ := r i
  obtain ⟨p,q,s⟩ := a j hj
  exact ⟨j,p,q.trans u,s.trans w⟩

theorem later (i : Fin d) (fresh : i ∉ S) (a b : Point n m) :
    Extends S e f (insert i S) (update e i (some a)) (update f i (some b)) := by
  intro j hj
  have ne : j ≠ i := fun eq => fresh (eq ▸ hj)
  exact ⟨mem_insert_of_mem hj,update_of_ne ne _ _,update_of_ne ne _ _⟩

theorem Extends.trans (a : Extends S e f T e' f') (b : Extends T e' f' U e'' f'') :
    Extends S e f U e'' f'' := by
  intro j hj
  obtain ⟨p,q,r⟩ := a j hj
  obtain ⟨s,t,u⟩ := b j p
  exact ⟨s,t.trans q,u.trans r⟩

variable [Fintype I] [Fintype A]
abbrev Tail (i : I) := {j : I // j ≠ i}
def tail (i : I) (x : I → A) : Tail i → A := fun j => x j.val

theorem triangular (i : I) (p : Equiv.Perm A)
    (q : A → Equiv.Perm (Tail i → A)) :
    ∃ u : Equiv.Perm (I → A), ∀ x, u x i = p (x i) ∧
      tail i (u x) = q (x i) (tail i x) := by
  let w (x : I → A) (j : I) :=
    if h : j = i then p (x i) else q (x i) (tail i x) ⟨j,h⟩
  have a (x) : w x i = p (x i) := by simp [w]
  have b (x) : tail i (w x) = q (x i) (tail i x) := by
    funext j
    simp [tail,w,j.property]
  have inj : Injective w := by
    intro x y h
    have e := p.injective ((a x).symm.trans ((congrFun h i).trans (a y)))
    have t := congrArg (tail i) h
    rw [b,b,e] at t
    have l := (q (y i)).injective t
    funext j
    by_cases v : j = i
    · rwa [v]
    · exact congrFun l ⟨_,v⟩
  exact ⟨Equiv.ofBijective w ⟨inj,Finite.injective_iff_surjective.mp inj⟩,fun x => ⟨a x,b x⟩⟩

end TensorFrontier.Counting.Play
