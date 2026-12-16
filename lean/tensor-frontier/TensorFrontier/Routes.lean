import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Vertex linkages and separators

We use a symmetric relation on a finite ground set. All paths stay in
a specified region. A linkage is recorded by its connected packets,
which may subsequently be thinned to simple paths.
-/
noncomputable section
open Finset
open scoped Classical
namespace TensorFrontier.Route
variable {V : Type} {E D : V → V → Prop} {U A B S T L R : Finset V}
  {x y z : V} {k n : ℕ}

def Sym (E : V → V → Prop) := ∀ ⦃a b⦄, E a b → E b a

inductive Reach (E : V → V → Prop) (U : Finset V) : V → V → Prop
  | stay {x : V} : x ∈ U → Reach E U x x
  | step {x y z : V} : x ∈ U → E x y → Reach E U y z → Reach E U x z

def Solid (E : V → V → Prop) (U : Finset V) :=
  ∀ ⦃x⦄, x ∈ U → ∀ ⦃y⦄, y ∈ U → Reach E U x y

namespace Reach

theorem first (p : Reach E U x y) : x ∈ U := by cases p <;> assumption
theorem last (p : Reach E U x y) : y ∈ U := by induction p <;> assumption

theorem join (p : Reach E U x y) (q : Reach E U y z) : Reach E U x z := by
  induction p with
  | stay => exact q
  | step hx a _ ih => exact .step hx a (ih q)

theorem rev (p : Reach E U x y) (h : Sym E) : Reach E U y x := by
  induction p with
  | stay hx => exact .stay hx
  | step hx a w ih => exact ih.join (.step w.first (h a) (.stay hx))

theorem extend (p : Reach E U x y) (u : U ⊆ S) : Reach E S x y := by
  induction p with
  | stay hx => exact .stay (u hx)
  | step hx a _ ih => exact .step (u hx) a ih

theorem enlarge (p : Reach E U x y) (e : ∀ ⦃a b⦄, E a b → D a b) : Reach D U x y := by
  induction p with
  | stay hx => exact .stay hx
  | step hx a _ ih => exact .step hx (e a) ih

theorem closed (p : Reach E U x y) {Q : V → Prop} (hx : Q x)
    (step : ∀ ⦃a⦄, a ∈ U → Q a → ∀ ⦃b⦄, b ∈ U → E a b → Q b) : Q y := by
  induction p with
  | stay => exact hx
  | step ha e w ih => exact ih (step ha hx w.first e)

end Reach

theorem solid_one (x : V) : Solid E {x} := by
  intro a ha b hb
  rw [mem_singleton.mp ha,mem_singleton.mp hb]
  exact .stay (mem_singleton_self _)

theorem Solid.union (a : Solid E A) (b : Solid E B) (x : V) (hx : x ∈ A) (hx' : x ∈ B) :
    Solid E (A ∪ B) := by
  intro y hy z hz
  have p : Reach E (A ∪ B) y x := by
    rcases mem_union.mp hy with h|h
    · exact (a h hx).extend subset_union_left
    · exact (b h hx').extend subset_union_right
  apply p.join
  rcases mem_union.mp hz with h|h
  · exact (a hx h).extend subset_union_left
  · exact (b hx' h).extend subset_union_right

theorem Solid.bridge (a : Solid E A) (b : Solid E B) (s : Sym E)
    (hx : x ∈ A) (hy : y ∈ B) (e : E x y) : Solid E (A ∪ B) := by
  have v (z) (hz : z ∈ A ∪ B) : Reach E (A ∪ B) x z := by
    rcases mem_union.mp hz with h|h
    · exact (a hx h).extend subset_union_left
    · exact .step (mem_union_left _ hx) e ((b hy h).extend subset_union_right)
  exact fun _ hi _ hj => ((v _ hi).rev s).join (v _ hj)

theorem Solid.enlarge (h : Solid E A) (e : ∀ ⦃a b⦄, E a b → D a b) : Solid D A :=
  fun _ ha _ hb => (h ha hb).enlarge e

structure Pack (E : V → V → Prop) (U A B : Finset V) (S : Finset V) : Prop where
  inside : S ⊆ U
  solid : Solid E S
  start : ∃ x ∈ S, x ∈ A
  finish : ∃ x ∈ S, x ∈ B

structure Bundle (E : V → V → Prop) (U A B : Finset V) (I : Type) where
  bag : I → Finset V
  ok : ∀ i, Pack E U A B (bag i)
  sep : ∀ ⦃i j x⦄, x ∈ bag i → x ∈ bag j → i = j

structure Cut (E : V → V → Prop) (U A B : Finset V) where
  left : Finset V
  right : Finset V
  ls : left ⊆ U
  rs : right ⊆ U
  apart : ∀ ⦃x⦄, x ∈ left → x ∉ right
  no : ∀ ⦃x⦄, x ∈ left → ∀ ⦃y⦄, y ∈ right → ¬ E x y
  src : ∀ ⦃x⦄, x ∈ A → x ∉ right
  dst : ∀ ⦃x⦄, x ∈ B → x ∉ left

def Cut.wall (c : Cut E U A B) := U \ (c.left ∪ c.right)

def Enough (E : V → V → Prop) (U A B : Finset V) (k : ℕ) :=
  ∀ c : Cut E U A B, k ≤ c.wall.card

end TensorFrontier.Route
