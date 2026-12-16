import TensorFrontier.LeftRight

/-! # A threshold in the first arrival times along a row -/
noncomputable section
open Finset
open scoped Classical
namespace TensorFrontier.Route
variable {V : Type} {E D : V → V → Prop} {U A B S T L R : Finset V}
  {x y z : V} {k n : ℕ}
variable {h d r m N : ℕ} {I J : Type}

theorem threshold (f : J → ℕ) {X : Finset J} (inj : Set.InjOn f X) (size : k < X.card) :
    ∃ x ∈ X, ∃ Y ⊆ X, ∃ Z ⊆ X, Y.card = k ∧ Z.card + k = X.card ∧
      (∀ y ∈ Y, f y < f x) ∧ ∀ z ∈ Z, f x ≤ f z := by
  induction k generalizing X with
  | zero =>
    obtain ⟨x,hx,m⟩ := X.exists_min_image f (card_pos.mp size)
    exact ⟨x,hx,∅,empty_subset _,X,Subset.rfl,rfl,rfl,by simp,m⟩
  | succ k ih =>
    obtain ⟨u,hu,m⟩ := X.exists_min_image f (card_pos.mp (by omega))
    have sub := erase_subset u X
    have c := card_erase_of_mem hu
    obtain ⟨x,hx,Y,hy,Z,hz,y,z,l,r⟩ := ih (X := X.erase u) (inj.mono sub) (by omega)
    have nu : u ∉ Y := fun t => notMem_erase _ _ (hy t)
    refine ⟨x,sub hx,insert u Y,insert_subset hu (hy.trans sub),Z,hz.trans sub,
      by rw [card_insert_of_notMem nu,y],by omega,?_,r⟩
    intro a ha
    rcases mem_insert.mp ha with rfl|t
    · exact (m x (sub hx)).lt_of_ne fun eq => (mem_erase.mp hx).1 (inj (sub hx) hu eq.symm)
    exact l a t

namespace Track

def arrival (q : Track E U A B) (S : Finset V) := if h : q.Hit S then Nat.find h else 0

theorem arrives {q : Track E U A B} (h : q.Hit S) :
    q.arrival S ≤ q.len ∧ q.node (q.arrival S) ∈ S := by
  rw [arrival,dite_eq_left h]
  exact Nat.find_spec h

theorem earliest {q : Track E U A B} (h : q.Hit S) {a} (ha : a ≤ q.len)
    (mem : q.node a ∈ S) : q.arrival S ≤ a := by
  rw [arrival,dite_eq_left h]
  exact Nat.find_min' h ⟨ha,mem⟩

end Track

namespace Columns

variable (p : Columns E U J) (q : Track D U A B) {X : Finset J} {j : J}

theorem arrival_inj (hit : ∀ j ∈ X, q.Hit (p.bag j)) :
    Set.InjOn (fun j => q.arrival (p.bag j)) X := by
  intro i hi j hj eq
  have a := (Track.arrives (hit i hi)).2
  change q.arrival (p.bag i) = q.arrival (p.bag j) at eq
  rw [eq] at a
  exact p.sep a (Track.arrives (hit j hj)).2

theorem transition (hit : q.Hit (p.bag j)) {t} (he : q.arrival (p.bag j) = t+1) :
    t < q.len ∧ ¬p.Shared (q.node t) (q.node (t+1)) := by
  obtain ⟨l,r⟩ := Track.arrives hit
  rw [he] at l r
  refine ⟨l,?_⟩
  rintro ⟨i,hi,hi'⟩
  have eq := p.sep hi' r
  subst i
  have := Track.earliest hit (a := t) (by omega) hi
  omega

end Columns

end TensorFrontier.Route
