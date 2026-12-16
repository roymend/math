import TensorFrontier.PlugSimple
import TensorFrontier.NetworkGirth

/-!
# Cutting open one matching edge preserves the girth bound

In the intersection with a copy of the plug, the only possible
exception to the two-neighbor condition is an endpoint of its
deleted edge whose opposite endpoint is absent from the set.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic

namespace Girth
variable {g : ℕ} {X V : Type}

variable {G : Network V} {D : Plug X} {S : Finset (Vertex V X)}

def Two (G : Network V) (D : Plug X) (S : Finset (Vertex V X)) :=
  ∀ z ∈ S, ∃ i j, i ≠ j ∧ (replace G D).dst z i ∈ S ∧ (replace G D).dst z j ∈ S

theorem meets_plug (hs : S.Nonempty) (many : Two G D S) :
    ∃ v l z, inner v l z ∈ S := by
  obtain ⟨⟨v,x|⟨l,z⟩⟩,h⟩ := hs
  · obtain ⟨i,j,ne,hi,hj⟩ := many _ h
    have go (k : Letter) (nk : k ≠ 0) (hk : (replace G D).dst (old v x) k ∈ S) :
        ∃ w l z, inner w l z ∈ S := by
      change (start G D v (entry.symm (x,k))).1 ∈ S at hk
      cases e : entry.symm (x,k) with
      | inl _ => exact (nk (only_zero e)).elim
      | inr a =>
        rw [e] at hk
        exact ⟨_,_,_,hk⟩
    by_cases h0 : i = 0
    · exact go j (fun e => ne (h0.trans e.symm)) hj
    exact go i h0 hi
  · exact ⟨_,_,_,h⟩

variable [Fintype X]

def piece (S : Finset (Vertex V X)) (v : V) (l : Line) :=
  univ.filter (fun z => inner v l z ∈ S)

@[simp] theorem member {v : V} {l : Line} {z : Site X} :
    z ∈ piece S v l ↔ inner v l z ∈ S := by simp [piece]

theorem piece_le (v : V) (l : Line) : (piece S v l).card ≤ S.card := by
  refine card_le_card_of_injOn (inner v l) (fun _ h => member.mp h) ?_
  exact fun x _ y _ e => (Prod.mk.inj (Sum.inr.inj (Prod.mk.inj e).2)).2

variable {v : V} {l : Line} {z : Site X} {i : Letter}

theorem kept (h : (replace G D).dst (inner v l z) i ∈ S)
    (e : ¬(z.2 = D.origin ∧ i = 0)) : D.step z i ∈ piece S v l := by
  change (resume D v l z i).1 ∈ S at h
  simpa [resume,e] using h

theorem one_inside (many : Two G D S) (hz : z ∈ piece S v l) :
    ∃ i, D.step z i ∈ piece S v l := by
  obtain ⟨i,j,ne,hi,hj⟩ := many _ (member.mp hz)
  by_cases h : i = 0
  · exact ⟨j,kept hj (fun e => ne (h.trans e.2.symm))⟩
  exact ⟨i,kept hi (fun e => h e.2)⟩

def Poor (D : Plug X) (T : Finset (Site X)) (z : Site X) :=
  ¬∃ i j, i ≠ j ∧ D.step z i ∈ T ∧ D.step z j ∈ T

theorem exception (many : Two G D S) (hz : z ∈ piece S v l)
    (bad : Poor D (piece S v l) z) :
    z.2 = D.origin ∧ D.step z 0 ∉ piece S v l := by
  obtain ⟨i,j,ne,hi,hj⟩ := many _ (member.mp hz)
  constructor
  · by_contra n
    exact bad ⟨i,j,ne,kept hi (fun h => n h.1),kept hj (fun h => n h.1)⟩
  intro h
  refine bad ⟨i,j,ne,?_,?_⟩
  · by_cases e : i = 0
    · exact e.symm ▸ h
    exact kept hi (fun a => e a.2)
  · by_cases e : j = 0
    · exact e.symm ▸ h
    exact kept hj (fun a => e a.2)

theorem unique_exception {w : Site X} (many : Two G D S)
    (hz : z ∈ piece S v l) (hw : w ∈ piece S v l)
    (bz : Poor D (piece S v l) z) (bw : Poor D (piece S v l) w) : z = w := by
  obtain ⟨ez,n⟩ := exception many hz bz
  obtain ⟨ew,_⟩ := exception many hw bw
  by_cases e : z.1 = w.1
  · exact Prod.ext e (ez.trans ew.symm)
  have eq : D.step z 0 = w := by
    refine Prod.ext ?_ ((step_zero D z).trans (ez.trans ew.symm))
    rw [D.cross]
    revert e
    cases z.1 <;> cases w.1 <;> simp
  exact (n (eq.symm ▸ hw)).elim

theorem large (G : Network V) (rise : D.Rising g) : Large (replace G D) g := by
  intro S hs many
  obtain ⟨v,l,z,hz⟩ := meets_plug hs many
  apply le_trans _ (piece_le v l)
  by_cases e : ∃ w ∈ piece S v l, Poor D (piece S v l) w
  · obtain ⟨w,hw,bw⟩ := e
    refine rise.spread _ w hw (one_inside many hw) ?_
    intro u hu ne
    by_contra bad
    exact ne (unique_exception many hu hw bad bw)
  refine rise.spread _ z (member.mpr hz) (one_inside many (member.mpr hz)) ?_
  intro w hw _
  by_contra bad
  exact e ⟨w,hw,bad⟩

theorem high (G : Network V) (rise : D.Rising g) :
    g ≤ (underlying (replace G D)).egirth := (large G rise).egirth

end Girth

end TensorFrontier.Cubic
