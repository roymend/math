import TensorFrontier.ProfilePairs
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# A square enlargement preserving counting equivalence

Put one copy of the disjoint union of the original sorts on each
side. Retain the original rectangular block and fill the other
three blocks with zero. A new variable needs an original variable
and a bit, with the bit chosen outside the counting game.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Rectangular

namespace Square
open Counting Counting.Play Function
variable {n m d : ℕ} {S : Finset (Fin d)} {X Y : Table n m}
  {e f : Env d n m} {i j : Fin d}

def entry (X : Table n m) : Point n m → Point n m → ℚ
  | .inl x, .inr y => X x y
  | _, _ => 0

def square (X : Table n m) : Table (n+m) (n+m) :=
  fun i j => entry X (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)

def put (b : Bool) (x : Point n m) : Point (n+m) (n+m) :=
  if b then .inr (finSumFinEquiv x) else .inl (finSumFinEquiv x)

def copy (e : Env d n m) (b : Fin d → Bool) : Env d (n+m) (n+m) :=
  fun i => (e i).map (put (b i))

def Filled (S : Finset (Fin d)) (e f : Env d n m) :=
  ∀ i ∈ S, ∃ u v, e i = some u ∧ f i = some v

theorem put_eq {a b : Bool} {u v : Point n m} :
    put a u = put b v ↔ a = b ∧ u = v := by
  cases a <;> cases b <;> simp [put]

theorem entry_eq (X : Table n m) (u v : Point n m) (r : ℚ) :
    entry X u v = r ↔ weighted X r (some u) (some v) ∨
      ((∀ t, ¬ weighted X t (some u) (some v)) ∧ 0 = r) := by
  cases u <;> cases v <;> simp [entry,weighted]

theorem edge (h : Same S X Y e f) (l : i ∈ S) (r : j ∈ S)
    {u v x y} (a : e i = some u) (b : e j = some v) (c : f i = some x) (g : f j = some y) :
    entry X u v = entry Y x y := by
  have w (t) : weighted X t (some u) (some v) ↔ weighted Y t (some x) (some y) := by
    rw [← a,← b,← c,← g]
    exact h.test (.edge i j t) (insert_subset l (singleton_subset_iff.mpr r))
  rw [entry_eq]
  simp_rw [w]
  exact (entry_eq _ _ _ _).mp rfl

theorem copy_update (b : Fin d → Bool) (e : Env d n m) (i : Fin d)
    (x : Point n m) (s : Bool) :
    copy (update e i (some x)) (update b i s) = update (copy e b) i (some (put s x)) := by
  funext j
  by_cases a : j = i
  · subst j;simp [copy]
  simp [copy,a]

theorem filled_update (h : Filled S e f) (i : Fin d) (x y) :
    Filled (insert i S) (update e i (some x)) (update f i (some y)) := by
  intro j a
  by_cases b : j = i
  · subst j
    exact ⟨x,y,by simp,by simp⟩
  simpa only [update_of_ne b] using h j ((mem_insert.mp a).resolve_left b)

theorem respond (h : Same S X Y e f) (i : Fin d) :
    ∃ π : Equiv.Perm (Point n m), ∀ x,
      Same (insert i S) X Y (update e i (some x)) (update f i (some (π x))) :=
  reply (X := X) (Y := Y) (d := d) id
    (fun _ _ _ a _ _ t => a.count _ t) _ _ _ h i

end Square

end TensorFrontier.Hom.Rectangular
