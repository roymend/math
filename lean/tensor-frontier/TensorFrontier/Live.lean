import TensorFrontier.Advance

/-! # A model of a growing forest with one mark per branch set -/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom
open Pattern Route
namespace Sweep
variable {P : Pattern} {w k : ℕ} {x y z : P.V}
open Border
variable {a b c d : Border P}
variable {V : Type} {E : V → V → Prop} {H : V → Finset P.V} {S : Finset V} {v : V}

structure Live (a : Border P) (E : V → V → Prop) (S : Finset V) (H : V → Finset P.V) : Prop where
  inside : ∀ ⦃i⦄, i ∈ S → H i ⊆ a.seen
  hit : ∀ i ∈ S, ∃ x ∈ H i, x ∈ a.front
  solid : ∀ ⦃i⦄, i ∈ S → Solid P.Adj (H i)
  sep : ∀ ⦃i⦄, i ∈ S → ∀ ⦃j⦄, j ∈ S → ∀ ⦃x⦄, x ∈ H i → x ∈ H j → i = j
  join : ∀ ⦃i⦄, i ∈ S → ∀ ⦃j⦄, j ∈ S → E i j → ∃ x ∈ H i, ∃ y ∈ H j, P.Adj x y

namespace Live

theorem push (h : Live a E S H) (l : a ≤ b)
    (p : Linked P.Adj (b.seen \ a.past) a.front b.front a.size) :
    ∃ K, Live b E S K := by
  obtain ⟨p⟩ := p
  obtain ⟨e,he⟩ := p.saturate (S := a.front) (by rw [Fintype.card_fin];rfl)
    (fun i => (p.ok i).start)
  have mark (i : V) (hi : i ∈ S) : ∃ j, (e j).val ∈ H i := by
    obtain ⟨x,hx,hf⟩ := h.hit i hi
    obtain ⟨j,hj⟩ := e.surjective ⟨x,hf⟩
    exact ⟨j,by rw [hj];exact hx⟩
  let f (i : V) (hi : i ∈ S) := (mark i hi).choose
  have hf (i) (hi : i ∈ S) : (e (f i hi)).val ∈ H i := (mark i hi).choose_spec
  let K (i : V) := if hi : i ∈ S then H i ∪ p.bag (f i hi) else ∅
  have hk (i) (hi : i ∈ S) : K i = H i ∪ p.bag (f i hi) := dite_eq_left hi
  have cross {i j x} (hi : i ∈ S) (hj : j ∈ S)
      (hx : x ∈ H i) (hy : x ∈ p.bag (f j hj)) : i = j := by
    have mem : x ∈ a.front :=
      mem_sdiff.mpr ⟨h.inside hi hx,(mem_sdiff.mp ((p.ok _).inside hy)).2⟩
    have eq := p.saturate_unique e he _ hy mem
    exact h.sep hi hj hx (eq ▸ hf j hj)
  refine ⟨K,?_,?_,?_,?_,?_⟩
  · intro i hi
    rw [hk i hi]
    exact union_subset ((h.inside hi).trans l.2) ((p.ok _).inside.trans sdiff_subset)
  · intro i hi
    rw [hk i hi]
    obtain ⟨x,hx,hf⟩ := (p.ok (f i hi)).finish
    exact ⟨x,mem_union_right _ hx,hf⟩
  · intro i hi
    rw [hk i hi]
    convert (h.solid hi).union (p.ok (f i hi)).solid _ (hf i hi) (he _) using 1
    ext; simp
  · intro i hi j hj x hx hy
    rw [hk i hi] at hx
    rw [hk j hj] at hy
    rcases mem_union.mp hx with u|u <;> rcases mem_union.mp hy with v|v
    · exact h.sep hi hj u v
    · exact cross hi hj u v
    · exact (cross hj hi v u).symm
    · have eq := p.sep u v
      have he := hf i hi
      rw [eq] at he
      exact h.sep hi hj he (hf j hj)
  · intro i hi j hj e
    rw [hk i hi,hk j hj]
    obtain ⟨x,hx,y,hy,adj⟩ := h.join hi hj e
    exact ⟨x,mem_union_left _ hx,y,mem_union_left _ hy,adj⟩

theorem attach (h : Live a E S H) (nv : v ∉ S) (nz : z ∉ a.seen)
    (endpt : ∀ i ∈ insert v S, ¬ E v i)
    (adj : ∀ i ∈ S, E i v → ∃ x ∈ H i, P.Adj x z) :
    ∃ K, Live (add a z) E (insert v S) K := by
  let K (i : V) := if i = v then {z} else H i
  have atv : K v = {z} := ite_eq_left rfl
  have old {i : V} (hi : i ∈ S) : K i = H i := ite_eq_right (by rintro rfl; contradiction)
  have ne {i x} (hi : i ∈ S) (hx : x ∈ K i) (hy : x ∈ K v) : False := by
    rw [atv] at hy
    rw [old hi,mem_singleton.mp hy] at hx
    exact nz (h.inside hi hx)
  refine ⟨K,?_,?_,?_,?_,?_⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl|u
    · rw [atv];exact singleton_subset_iff.mpr (mem_insert_self ..)
    · rw [old u];exact (h.inside u).trans (add_le a z).2
  · intro i hi
    rw [add_front nz]
    rcases mem_insert.mp hi with rfl|u
    · rw [atv];exact ⟨z,mem_singleton_self _,mem_insert_self ..⟩
    · rw [old u]
      obtain ⟨x,hx,hf⟩ := h.hit _ u
      exact ⟨x,hx,mem_insert_of_mem hf⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl|u
    · rw [atv];exact solid_one _
    · rw [old u];exact h.solid u
  · intro i hi j hj x hx hy
    rcases mem_insert.mp hi with rfl|u <;> rcases mem_insert.mp hj with rfl|t
    · rfl
    · exact (ne t hy hx).elim
    · exact (ne u hx hy).elim
    · rw [old u] at hx
      rw [old t] at hy
      exact h.sep u t hx hy
  · intro i hi j hj e
    rcases mem_insert.mp hi with rfl|u
    · exact (endpt _ hj e).elim
    rw [old u]
    rcases mem_insert.mp hj with rfl|t
    · rw [atv]
      obtain ⟨x,hx,ex⟩ := adj _ u e
      exact ⟨_,hx,_,mem_singleton_self _,ex⟩
    · rw [old t];exact h.join u t e

theorem model [Fintype V] (h : Live a E univ H) : Nonempty (Minor P E) :=
  ⟨⟨H,fun i => let ⟨_,hx,_⟩ := h.hit i (mem_univ _); ⟨_,hx⟩,
    fun _ => connected (h.solid (mem_univ _)),
    fun hx hy => h.sep (mem_univ _) (mem_univ _) hx hy,
    fun e => h.join (mem_univ _) (mem_univ _) e⟩⟩

end Live

end Sweep
end TensorFrontier.Hom
