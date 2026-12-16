import TensorFrontier.OrbitGrowth
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Count

/-!
# Gate data and paths in formulas

A multiset can change only if the multiplicity of some element
changes. To separate a before-image from an after-image one fixes
that element and its preimage. For ordered lists a single changed
position suffices. The second observation keeps the union of the
supports on a formula path bounded independently of its length.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Sym

namespace Action
variable {n : ℕ} {S T U : Finset (Name n)} {i j : Name n} {π ρ : Γ n}
variable {α : Type} {A : Action n α} {x : α}

variable {k : ℕ}

def Small (A : Action n α) (k : ℕ) (x : α) :=
  ∃ S : Finset (Name n), S.card ≤ k ∧ A.Supports S x

theorem Small.move (h : A.Small k x) (π : Γ n) : A.Small k (A.move π x) := by
  obtain ⟨S,b,w⟩ := h
  exact ⟨_,card_image_le.trans b,w.transport π⟩

def bag (A : Action n α) : Action n (Multiset α) where
  move π s := s.map (A.move π)
  one s := by simp [show A.move 1 = id from funext A.one]
  mul π ρ s := by
    simp only [Multiset.map_map,show A.move (π*ρ) = A.move π ∘ A.move ρ from
      funext (A.mul π ρ)]

def chain (A : Action n α) : Action n (List α) where
  move π s := s.map (A.move π)
  one s := by simp [show A.move 1 = id from funext A.one]
  mul π ρ s := by
    simp only [List.map_map,show A.move (π*ρ) = A.move π ∘ A.move ρ from
      funext (A.mul π ρ)]

theorem count_move (A : Action n α) (s : Multiset α) (π : Γ n) (y : α) :
    (A.bag.move π s).count y = s.count (A.move π⁻¹ y) := by
  simpa only [A.redo,bag] using
    Multiset.count_map_eq_count' _ s (A.inj π) (A.move π⁻¹ y)

theorem bag_witness {s : Multiset α} (h : ∀ y ∈ s, A.Small k y) :
    A.bag.Distinguishable (k+k) s := by
  intro π e
  rw [Ne,Multiset.ext] at e
  push Not at e
  obtain ⟨y,hy⟩ := e
  rw [A.count_move] at hy
  have small : A.Small k y := by
    by_cases mem : y ∈ s
    · exact h y mem
    have z : A.move π⁻¹ y ∈ s := by
      by_contra no
      exact hy ((Multiset.count_eq_zero.mpr no).trans (Multiset.count_eq_zero.mpr mem).symm)
    simpa only [A.redo] using (h _ z).move π
  obtain ⟨T,ht,st⟩ := small.move π⁻¹
  obtain ⟨S,hs,ss⟩ := small
  refine ⟨S ∪ T,(card_union_le ..).trans (Nat.add_le_add hs ht),?_⟩
  intro σ τ fs ft eq
  have hz := congrArg (fun t : Multiset α => t.count y) eq
  rw [A.count_move,A.count_move,mul_inv_rev,A.mul,
    st _ (ft.sub subset_union_right).inv,ss _ (fs.sub subset_union_left).inv] at hz
  exact hy hz.symm

theorem chain_stable {L : List α} :
    A.chain.move π L = L ↔ ∀ y ∈ L, A.move π y = y := by
  change List.map _ _ = _ ↔ _
  exact ⟨fun h => List.map_eq_map_iff.mp (h.trans (List.map_id L).symm),
    fun h => (List.map_congr_left (g := id) h).trans (List.map_id L)⟩

theorem chain_witness {L : List α} (h : ∀ y ∈ L, A.Small k y) :
    A.chain.Distinguishable k L := by
  intro π e
  rw [Ne,chain_stable] at e
  push Not at e
  obtain ⟨y,hy,ne⟩ := e
  obtain ⟨S,b,w⟩ := h y hy
  refine ⟨S,b,fun σ τ fs ft eq => ?_⟩
  have hz := (List.map_eq_map_iff.mp (show L.map (A.move σ) = L.map (A.move (π*τ))
    from eq)) _ hy
  rw [A.mul,w _ ft,w _ fs] at hz
  exact ne hz.symm

theorem chain_support {L : List α} :
    A.chain.Supports S L ↔ ∀ y ∈ L, A.Supports S y :=
  ⟨fun h y hy p hp => chain_stable.mp (h p hp) y hy,
    fun h p hp => chain_stable.mpr fun y hy => h y hy p hp⟩

end Action

end TensorFrontier.Hom.Sym
