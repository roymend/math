import TensorFrontier.FiniteProfile

/-! # Rebinding a variable by a bijection of either sort -/
noncomputable section
open Finset Function
open scoped Classical BigOperators
namespace TensorFrontier.Counting.Play

variable {A : Type} {d n m : ℕ} {X Y : Table n m} {S : Finset (Fin d)}
  {e f : Env d n m} {i : Fin d}

def hits (X : Table n m) (e : Env d n m) (i : Fin d) (p : Formula d)
    (x : Point n m) : ℕ := if p.eval X (update e i (some x)) then 1 else 0

theorem Same.count (h : Same S X Y e f) (p : Formula d) (a : p.free ⊆ insert i S) :
    ∑ x : Point n m, hits X e i p x = ∑ x : Point n m, hits Y f i p x := by
  let r := ∑ x, hits X e i p x
  have free : (Formula.count i r p).free ⊆ S := by
    intro j hj
    obtain ⟨ne,m⟩ := mem_erase.mp hj
    exact (mem_insert.mp (a m)).resolve_left ne
  apply Eq.symm
  rw [Fintype.sum_sum_type]
  apply (h.test _ free).mp
  exact (Fintype.sum_sum_type (hits X e i p)).symm

def Replies (d : ℕ) (X Y : Table n m) (v : A → Point n m) :=
  ∀ (S : Finset (Fin d)) e f, Same S X Y e f → ∀ i, ∃ u : Equiv.Perm A, ∀ x,
    Same (insert i S) X Y (update e i (some (v x))) (update f i (some (v (u x))))

theorem reply [Fintype A] (v : A → Point n m)
    (step : ∀ (S : Finset (Fin d)) e f, Same S X Y e f → ∀ (i : Fin d) (p : Formula d),
      p.free ⊆ insert i S → ∑ x, hits X e i p (v x) = ∑ x, hits Y f i p (v x)) :
    Replies d X Y v := by
  intro S e f a i
  let L (x : A) : State d n m := (X,update e i (some (v x)))
  let R (x : A) : State d n m := (Y,update f i (some (v x)))
  apply Hom.match_tally (f := fun x => profile (insert i S) (L x))
    (g := fun x => profile (insert i S) (R x))
  funext b
  obtain ⟨p,hp,yes,no⟩ := finite_test b (univ.image L ∪ univ.image R)
  have eq (x) (hx : x ∈ univ.image L ∪ univ.image R) :
      p.eval x.1 x.2 ↔ profile (insert i S) x = b := ⟨no x hx,yes x⟩
  have l (x) : hits X e i p (v x) = if profile (insert i S) (L x) = b then 1 else 0 :=
    if_congr (eq (L x) (mem_union_left _ (mem_image_of_mem _ (mem_univ _)))) rfl rfl
  have r (x) : hits Y f i p (v x) = if profile (insert i S) (R x) = b then 1 else 0 :=
    if_congr (eq (R x) (mem_union_right _ (mem_image_of_mem _ (mem_univ _)))) rfl rfl
  have u := step S e f a i p hp
  simp only [l,r,sum_boole] at u
  rw [Hom.tally_filter,Hom.tally_filter]
  exact u

theorem left (X Y : Table n m) (d : ℕ) : Replies d X Y Sum.inl := by
  apply reply
  intro S e f a i p hp
  have t := a.count (.and (.left i) p) (i := i) (union_subset
    (singleton_subset_iff.mpr (mem_insert_self _ _)) hp)
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type] at t
  simpa [hits,Formula.eval] using t

theorem right (X Y : Table n m) (d : ℕ) : Replies d X Y Sum.inr := by
  apply reply
  intro S e f a i p hp
  have t := a.count (.and (.right i) p) (i := i) (union_subset
    (singleton_subset_iff.mpr (mem_insert_self _ _)) hp)
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type] at t
  simpa [hits,Formula.eval] using t

end TensorFrontier.Counting.Play
