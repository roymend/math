import TensorFrontier.MixedPair
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.EquivFin

/-!
# Active positions and reference positions

Each color has q active positions and a reference position
outside the active set. The original arrangement puts one copy of
the exceptional type in each color and baseline types elsewhere
in these positions. The exterior may have arbitrary additional types.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj.Saturated

abbrev Slot (k q : ℕ) := Fin k × Option (Fin q)
def reserve (k q : ℕ) := k*(q+1)+1
def threshold (D k q : ℕ) := D*(D*reserve k q) + D*(D*reserve k q)

variable {X Y : Type} [Fintype X] {M : X → Y → Bool} {h k q : ℕ}

structure Side (M : X → Y → Bool) (k q : ℕ) where
  cutoff : ℕ
  pair : Pairing M cutoff (reserve k q)
  site : Slot k q ↪ X
  seed : Fin q
  initial : ∀ s, M (site s) = if s.2 = some seed then M pair.alt else M pair.base

theorem large_family (P : Pairing M h (reserve k q)) (x : X) (hx : h ≤ mass M x) :
    ∃ e : Slot k q ↪ X, ∀ s, M (e s) = M x := by
  let A := univ.filter fun a => M a = M x
  have big : Fintype.card (Slot k q) ≤ Fintype.card ↥A := by
    rw [Fintype.card_coe]
    have c : A.card = mass M x := rfl
    rw [c]
    have t := P.gap x hx
    simp only [Slot,Fintype.card_prod,Fintype.card_option,Fintype.card_fin]
    unfold reserve at *
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le big
  exact ⟨e.trans (Function.Embedding.subtype _),fun s => (mem_filter.mp (e s).property).2⟩

def chooseSlot (i : Fin q) (u v : Slot k q ↪ X) (s : Slot k q) :=
  if s.2 = some i then v s else u s

theorem allocate [NeZero q] (P : Pairing M h (reserve k q)) :
    ∃ L : Side M k q, L.pair.base = P.base ∧ L.pair.alt = P.alt := by
  obtain ⟨u,hu⟩ := large_family P _ P.first
  obtain ⟨v,hv⟩ := large_family P _ P.second
  have ne (s t) : u s ≠ v t := fun a =>
    P.distinct ((hu s).symm.trans ((congrArg M a).trans (hv t)))
  have inj : Function.Injective (chooseSlot 0 u v) := by
    intro s t a
    unfold chooseSlot at a
    split_ifs at a
    · exact v.injective a
    · exact (ne t s a.symm).elim
    · exact (ne s t a).elim
    · exact u.injective a
  refine ⟨⟨h,P,⟨_,inj⟩,0,?_⟩,rfl,rfl⟩
  intro s
  change M (chooseSlot 0 u v s) = _
  simp [chooseSlot,apply_ite M,hu,hv]

variable [Fintype Y]

structure Layout (M : X → Y → Bool) (k q : ℕ) where
  rows : Side M k q
  cols : Side (Function.swap M) k q
  nz : mixed M rows.pair.base rows.pair.alt cols.pair.base cols.pair.alt ≠ 0

theorem layout_or_thin {D : ℕ} (k q : ℕ) [NeZero q]
    (a : (types M).card ≤ D) (b : (types (Function.swap M)).card ≤ D) :
    Nonempty (Layout M k q) ∨ Thin M (threshold D k q) := by
  obtain ⟨h,_,u,hu⟩ := gap M a (Nat.succ_pos _ : 0 < reserve k q)
  obtain ⟨t,_,v,hv⟩ := gap (Function.swap M) b (Nat.succ_pos _ : 0 < reserve k q)
  by_cases e : Thin M (threshold D k q)
  · exact Or.inr e
  have na := mt (thin_iff M _).mpr e
  have fail : ¬ ∀ x ∉ rare M h, ∀ y ∉ rare M h, ∀ i ∉ rare (Function.swap M) t,
      ∀ j ∉ rare (Function.swap M) t, mixed M x y i j = 0 :=
    fun s => na ⟨_,_,Nat.add_le_add hu hv,s⟩
  simp only [not_rare] at fail
  push Not at fail
  obtain ⟨x,hx,y,hy,i,hi,j,hj,ne⟩ := fail
  obtain ⟨P,f⟩ := isolate_pair M u hx hy ne
  obtain ⟨Q,g⟩ := isolate_pair (Function.swap M) v hi hj (by rwa [mixed_swap])
  obtain ⟨L,l,r⟩ := allocate P
  obtain ⟨R,c,d⟩ := allocate Q
  refine Or.inl ⟨L,R,?_⟩
  rw [l,r,c,d,← mixed_swap]
  exact g

end TensorFrontier.Hom.Inj.Saturated
