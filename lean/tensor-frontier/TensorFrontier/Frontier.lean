import TensorFrontier.ZoneConversion
import TensorFrontier.Exclusion
import TensorFrontier.Menger

/-!
# The separation lattice and the projection of a sweep

This is a finite-set version of the projection step in the path-width
theorem. See P. Seymour, *A shorter proof of the path-width theorem*
(arXiv:2309.05100), Lemma 1.2. We project by intersecting the whole
sweep with a separation of minimum order in an interval.
-/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom
open Pattern Route
namespace Sweep
variable {P : Pattern} {w k : ℕ} {x y z : P.V}


theorem adjSym (P : Pattern) : Route.Sym P.Adj := fun _ _ e => e.symm

theorem joined {A : Finset P.V} (p : Reach P.Adj A x y) : Joined A x y := by
  induction p with
  | stay h => exact ⟨_,.stay h⟩
  | step h e _ ih => exact ⟨_,.step h e ih.choose_spec⟩

theorem connected {A : Finset P.V} (h : Solid P.Adj A) : Connected A :=
  fun _ hx _ hy => joined (h hx hy)

/-- `seen` vertices have been introduced, `past` vertices have also
been forgotten. All neighbors of forgotten vertices have been seen. -/
@[ext] structure Border (P : Pattern) where
  past : Finset P.V
  seen : Finset P.V
  sub : past ⊆ seen
  safe : ∀ ⦃x⦄, x ∈ past → ∀ ⦃y⦄, P.Adj x y → y ∈ seen

namespace Border

instance : Finite (Border P) :=
  Finite.of_injective (fun b => (b.past,b.seen)) fun _ _ e =>
    Border.ext (congrArg Prod.fst e) (congrArg Prod.snd e)
instance : Fintype (Border P) := Fintype.ofFinite _

instance : Lattice (Border P) where
  le a b := a.past ⊆ b.past ∧ a.seen ⊆ b.seen
  le_refl _ := ⟨Subset.rfl,Subset.rfl⟩
  le_trans _ _ _ h j := ⟨h.1.trans j.1,h.2.trans j.2⟩
  le_antisymm _ _ h j := Border.ext (Subset.antisymm h.1 j.1) (Subset.antisymm h.2 j.2)
  inf a b := ⟨a.past ∩ b.past,a.seen ∩ b.seen,inter_subset_inter a.sub b.sub,by
    intro x hx y e
    exact mem_inter.mpr ⟨a.safe (mem_inter.mp hx).1 e,b.safe (mem_inter.mp hx).2 e⟩⟩
  sup a b := ⟨a.past ∪ b.past,a.seen ∪ b.seen,union_subset_union a.sub b.sub,by
    intro x hx y e
    exact mem_union.mpr ((mem_union.mp hx).imp (fun h => a.safe h e) (fun h => b.safe h e))⟩
  inf_le_left _ _ := ⟨inter_subset_left,inter_subset_left⟩
  inf_le_right _ _ := ⟨inter_subset_right,inter_subset_right⟩
  le_inf _ _ _ h j := ⟨subset_inter h.1 j.1,subset_inter h.2 j.2⟩
  le_sup_left _ _ := ⟨subset_union_left,subset_union_left⟩
  le_sup_right _ _ := ⟨subset_union_right,subset_union_right⟩
  sup_le _ _ _ h j := ⟨union_subset h.1 j.1,union_subset h.2 j.2⟩

def first (P : Pattern) : Border P := ⟨∅,∅,Subset.rfl,by simp⟩
def front (a : Border P) := a.seen \ a.past
def size (a : Border P) := a.front.card
def weight (a : Border P) := a.seen.card + a.past.card

theorem first_le (a : Border P) : first P ≤ a := ⟨empty_subset _,empty_subset _⟩
theorem weight_mono {a b : Border P} (h : a ≤ b) : a.weight ≤ b.weight :=
  Nat.add_le_add (card_le_card h.2) (card_le_card h.1)

theorem eq_weight {a b : Border P} (h : a ≤ b) (r : b.weight ≤ a.weight) : a = b := by
  have h1 := card_le_card h.1
  have h2 := card_le_card h.2
  unfold weight at r
  exact Border.ext (eq_of_subset_of_card_le h.1 (by omega)) (eq_of_subset_of_card_le h.2 (by omega))

theorem count (a : Border P) : a.size + a.past.card = a.seen.card :=
  card_sdiff_add_card_eq_card a.sub

theorem modular (a b : Border P) : (a ⊓ b).size + (a ⊔ b).size = a.size + b.size := by
  have h := (a ⊔ b).count
  have g := (a ⊓ b).count
  change (a ⊔ b).size + (a.past ∪ b.past).card = (a.seen ∪ b.seen).card at h
  change (a ⊓ b).size + (a.past ∩ b.past).card = (a.seen ∩ b.seen).card at g
  have := card_union_add_card_inter a.past b.past
  have := card_union_add_card_inter a.seen b.seen
  have := a.count
  have := b.count
  omega

theorem boundary_sub (a : Border P) : boundary a.past ⊆ a.front := by
  intro x hx
  obtain ⟨hn,y,hy,e⟩ := boundary_iff.mp hx
  exact mem_sdiff.mpr ⟨a.safe hy e.symm,hn⟩

end Border

end Sweep
end TensorFrontier.Hom
