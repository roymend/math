import TensorFrontier.RisingGraph

/-!
# Size of subsets with at most one exceptional vertex

The exceptional vertex still has a neighbor. Using it as the base
of the height function produces every height below g inside the set.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic

namespace Girth
variable {g : ℕ} {X V : Type}

namespace Plug

variable {D : Plug X}

theorem Rising.spread (rise : D.Rising g) (S : Finset (Site X))
    (v : Site X) (hv : v ∈ S) (first : ∃ i, D.step v i ∈ S)
    (many : ∀ z ∈ S, z ≠ v → ∃ i j, i ≠ j ∧ D.step z i ∈ S ∧ D.step z j ∈ S) :
    g ≤ S.card := by
  obtain ⟨h,zero,one,up⟩ := rise v
  have levels (k : ℕ) (hk : k < g) : ∃ w ∈ S, h w = k := by
    induction k with
    | zero => exact ⟨_,hv,zero⟩
    | succ k ih =>
      obtain ⟨z,hz,rfl⟩ := ih (by omega)
      by_cases e : z = v
      · subst z
        obtain ⟨i,hi⟩ := first
        exact ⟨_,hi,by rw [one,zero]⟩
      obtain ⟨i,j,diff,hi,hj⟩ := many z hz e
      rcases up z i j diff (by omega) with hr|hr
      · exact ⟨_,hi,hr⟩
      · exact ⟨_,hj,hr⟩
  have sub : range g ⊆ S.image h := fun k hk =>
    mem_image.mpr (levels k (mem_range.mp hk))
  exact (card_range g) ▸ ((card_le_card sub).trans card_image_le)

end Plug

/-- This finite-set criterion suffices for large girth. We connect it to
Mathlib's extended girth of the underlying simple graph separately. -/
def Large (G : Network V) (g : ℕ) : Prop :=
  ∀ S : Finset V, S.Nonempty →
    (∀ z ∈ S, ∃ i j, i ≠ j ∧ G.dst z i ∈ S ∧ G.dst z j ∈ S) → g ≤ S.card

end Girth

end TensorFrontier.Cubic
