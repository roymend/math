import TensorFrontier.MatchingWitness

/-!
# Families indexed independently of the two host dimensions

The only graph restrictions built into the records are simplicity,
absence of isolated vertices and enough host positions for one copy.
There is no ordering or monotonicity condition on the index type.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj

theorem Matching.mono {G : Pattern} {j k : ℕ} (h : Matching G k) (le : j ≤ k) :
    Matching G j := by
  obtain ⟨e,a,b⟩ := h
  let f := Fin.castLEEmb le
  exact ⟨e ∘ f,a.comp f.injective,b.comp f.injective⟩

structure Family (I : Type) where
  G : I → Pattern
  n : I → ℕ
  m : I → ℕ
  simple : ∀ i, Simple (G i)
  left : ∀ i, (G i).l ≤ n i
  right : ∀ i, (G i).r ≤ m i

namespace Family
variable {I : Type} (P : Family I)

def size (i : I) := P.n i + P.m i
def gap (i : I) := min (P.n i - (P.G i).l) (P.m i - (P.G i).r)

def Bounded := ∃ k, ∀ i, ¬ Matching (P.G i) k
def Growing := ∀ g, ∃ H, ∀ i, H ≤ P.size i → g ≤ P.gap i
def PowerGap := ∃ p H : ℕ, ∀ i, H ≤ P.size i → P.size i ≤ (P.gap i)^p

theorem room (i : I) :
    (P.G i).l + P.gap i ≤ P.n i ∧ (P.G i).r + P.gap i ≤ P.m i := by
  have := P.left i
  have := P.right i
  unfold gap
  omega

theorem PowerGap.growing {P : Family I} (h : P.PowerGap) : P.Growing := by
  obtain ⟨p,H,le⟩ := h
  intro g
  refine ⟨H+g^p+1,fun i hi => ?_⟩
  by_contra! lt
  have := (le i (by omega)).trans (Nat.pow_le_pow_left lt.le p)
  omega

/-- A uniform implication for sufficiently large hosts and matchings
automatically handles the small hosts, even with infinitely many indices. -/
theorem small_exceptions {H k : ℕ}
    (h : ∀ i, H ≤ P.size i → ¬ Matching (P.G i) k) : P.Bounded := by
  refine ⟨max H k,fun i m => h i ?_ (m.mono (le_max_right ..))⟩
  exact (le_max_left ..).trans (m.bounds.1.trans ((P.left i).trans (Nat.le_add_right ..)))

end Family

end TensorFrontier.Hom.Inj
