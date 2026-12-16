import TensorFrontier.RouteCut

/-!
# Saturation and splicing

At a separator of the same size as a linkage, every packet has
one unique marked vertex in the separator. This supplies a bijection
between the packets of the two independent subproblems.
-/
noncomputable section
open Finset
open scoped Classical
namespace TensorFrontier.Route
variable {V : Type} {E D : V → V → Prop} {U A B S T L R : Finset V}
  {x y z : V} {k n : ℕ}

namespace Bundle
variable {I J : Type} (p : Bundle E U A B I)

def pick (f : J → I) (hf : Function.Injective f) : Bundle E U A B J :=
  ⟨p.bag ∘ f,fun j => p.ok (f j),fun _ _ _ hx hy => hf (p.sep hx hy)⟩

def bigger (u : U ⊆ T) : Bundle E T A B I :=
  ⟨p.bag,fun i => {p.ok i with inside := (p.ok i).inside.trans u},p.sep⟩

theorem counting [Fintype I] (hb : ∀ i, ∃ x ∈ p.bag i, x ∈ S) :
    Fintype.card I ≤ S.card := by
  choose f h h' using hb
  have inj : Function.Injective f := fun i j e => p.sep (h i) (e.symm ▸ h j)
  rw [← card_univ]
  exact card_le_card_of_injOn f (fun i _ => h' i) inj.injOn

theorem saturate [Fintype I] (hs : S.card = Fintype.card I)
    (hb : ∀ i, ∃ x ∈ p.bag i, x ∈ S) :
    ∃ e : I ≃ ↥S, ∀ i, (e i).val ∈ p.bag i := by
  choose f h h' using hb
  let g (i : I) : ↥S := ⟨f i,h' i⟩
  have inj : Function.Injective g := by
    intro i j eq
    have he : f i = f j := congrArg Subtype.val eq
    exact p.sep (h i) (he.symm ▸ h j)
  have bij := (Fintype.bijective_iff_injective_and_card g).2
    ⟨inj,by rw [Fintype.card_coe,hs]⟩
  exact ⟨Equiv.ofBijective g bij,h⟩

theorem saturate_unique (e : I ≃ ↥S) (he : ∀ i, (e i).val ∈ p.bag i) (i : I)
    (hx : x ∈ p.bag i) (hs : x ∈ S) : (e i).val = x := by
  obtain ⟨j,hj⟩ := e.surjective ⟨x,hs⟩
  have h := he j
  rw [hj] at h
  have eq := p.sep hx h
  exact congrArg Subtype.val ((congrArg e eq).trans hj)

include p in
theorem enough [Fintype I] : Enough E U A B (Fintype.card I) :=
  fun c => p.counting fun i => c.meets (p.ok i)

end Bundle

def Linked (E : V → V → Prop) (U A B : Finset V) (k : ℕ) :=
  Nonempty (Bundle E U A B (Fin k))

theorem Linked.enough (p : Linked E U A B k) : Enough E U A B k := by
  obtain ⟨p⟩ := p
  simpa using p.enough

theorem splice (c : Cut E U A B) (hc : c.wall.card = k)
    (h : Linked E (U \ c.right) A c.wall k)
    (g : Linked E (U \ c.left) c.wall B k) : Linked E U A B k := by
  obtain ⟨p⟩ := h
  obtain ⟨q⟩ := g
  obtain ⟨a,ha⟩ := p.saturate (S := c.wall) (by simp [hc]) fun i => (p.ok i).finish
  obtain ⟨b,hb⟩ := q.saturate (S := c.wall) (by simp [hc]) fun i => (q.ok i).start
  let f := a.trans b.symm
  have hb' (i) : (a i).val ∈ q.bag (f i) := by simpa [f] using hb (f i)
  have cross {i j v} (hi : v ∈ p.bag i) (hj : v ∈ q.bag (f j)) : i = j := by
    have l := mem_sdiff.mp ((p.ok i).inside hi)
    have r := mem_sdiff.mp ((q.ok _).inside hj)
    have hv := p.saturate_unique a ha i hi (c.in_wall.mpr ⟨l.1,r.2,l.2⟩)
    have hm := hb' i
    rw [hv] at hm
    exact f.injective (q.sep hm hj)
  refine ⟨⟨fun i => p.bag i ∪ q.bag (f i),?_,?_⟩⟩
  · intro i
    obtain ⟨x,hx,hx'⟩ := (p.ok i).start
    obtain ⟨y,hy,hy'⟩ := (q.ok (f i)).finish
    exact ⟨union_subset ((p.ok i).inside.trans sdiff_subset) ((q.ok _).inside.trans sdiff_subset),
      (p.ok i).solid.union (q.ok _).solid _ (ha i) (hb' i),
      ⟨x,mem_union_left _ hx,hx'⟩,⟨y,mem_union_right _ hy,hy'⟩⟩
  · intro i j x hi hj
    rcases mem_union.mp hi with l|l <;> rcases mem_union.mp hj with r|r
    · exact p.sep l r
    · exact cross l r
    · exact (cross r l).symm
    · exact f.injective (q.sep l r)

end TensorFrontier.Route
