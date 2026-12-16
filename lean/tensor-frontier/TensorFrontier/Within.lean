import TensorFrontier.Touch

/-! # Walks confined to a branch set of a minor -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom
namespace Pattern
variable {P : Pattern}

inductive Way (A : Finset P.V) : P.V → P.V → ℕ → Prop
  | stay {x} : x ∈ A → Way A x x 0
  | step {x y z n} : x ∈ A → P.Adj x y → Way A y z n → Way A x z (n+1)

def Joined (A : Finset P.V) (x y : P.V) := ∃ n, Way A x y n

def Connected (A : Finset P.V) := ∀ x ∈ A, ∀ y ∈ A, Joined A x y

def distance (A : Finset P.V) (x y : P.V) : ℕ :=
  if h : Joined A x y then Nat.find h else 0

variable {A B : Finset P.V} {x y z : P.V} {m n : ℕ}

theorem Way.start (h : Way A x y m) : x ∈ A := by cases h <;> assumption
theorem Way.finish (h : Way A x y m) : y ∈ A := by induction h <;> assumption

theorem Way.length_zero (h : Way A x y 0) : x = y := by cases h; rfl

theorem Way.one (hx : x ∈ A) (hy : y ∈ A) (a : P.Adj x y) : Way A x y 1 :=
  .step hx a (.stay hy)

theorem Way.concat (h : Way A x y m) (g : Way A y z n) : Way A x z (m+n) := by
  induction h with
  | stay => simpa using g
  | step hx a _ ih =>
    rw [Nat.succ_add]
    exact .step hx a (ih g)

theorem Way.reverse (h : Way A x y n) : Way A y x n := by
  induction h with
  | stay hx => exact .stay hx
  | step hx a w ih => exact ih.concat (.one w.start hx a.symm)

theorem Way.mono (h : Way A x y n) (le : A ⊆ B) : Way B x y n := by
  induction h with
  | stay hx => exact .stay (le hx)
  | step hx a _ ih => exact .step (le hx) a ih

theorem Joined.trans (h : Joined A x y) (g : Joined A y z) : Joined A x z := by
  obtain ⟨_,u⟩ := h
  obtain ⟨_,v⟩ := g
  exact ⟨_,u.concat v⟩

theorem Joined.symm (h : Joined A x y) : Joined A y x := by
  obtain ⟨_,w⟩ := h
  exact ⟨_,w.reverse⟩

theorem Joined.mono (h : Joined A x y) (le : A ⊆ B) : Joined B x y := by
  obtain ⟨_,w⟩ := h
  exact ⟨_,w.mono le⟩

theorem Joined.shortest (h : Joined A x y) : Way A x y (distance A x y) := by
  rw [distance,dite_eq_left h]
  exact Nat.find_spec h

theorem Way.bound (h : Way A x y n) : distance A x y ≤ n := by
  have j : Joined A x y := ⟨_,h⟩
  rw [distance,dite_eq_left j]
  exact Nat.find_min' j h

theorem Joined.positive (h : Joined A x y) (ne : x ≠ y) : 0 < distance A x y := by
  by_contra! h0
  have w := h.shortest
  rw [Nat.eq_zero_of_le_zero h0] at w
  exact ne w.length_zero

theorem Joined.triangle (h : Joined A x y) (g : Joined A x z) :
    distance A y z ≤ distance A x y + distance A x z :=
  (h.shortest.reverse.concat g.shortest).bound

end Pattern
end TensorFrontier.Hom
