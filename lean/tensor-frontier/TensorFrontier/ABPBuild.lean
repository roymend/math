import TensorFrontier.Machine

/-! # Realization by branching programs with affine edge labels -/
noncomputable section
open OAI OAI.Hierarchy OAI.Computability.VPVNP
open Finset MvPolynomial
open scoped Classical BigOperators
namespace TensorFrontier
namespace Build
variable {F σ : Type} [Field F] {m : Model} {A B : Set (MvPolynomial σ F)}
  {p q : MvPolynomial σ F} {s t : ℕ}
variable [Fintype σ]
namespace Branch

def holds (A : Set (MvPolynomial σ F)) (s : ℕ) :=
  ∃ n, ∃ g : Rows F σ n, n + g.edgeCount ≤ s ∧
    ∀ p ∈ insert 0 (insert 1 A), ∃ i, g.values i = p

theorem shrink (h : holds A s) (sub : insert 0 (insert 1 B) ⊆ insert 0 (insert 1 A))
    (le : s ≤ t) : holds B t := by
  obtain ⟨n,g,hn,hg⟩ := h
  exact ⟨n,g,hn.trans le,fun p hp => hg p (sub hp)⟩

theorem pair (h : holds A s) (l : p ∈ A) (r : q ∈ A) (a b : Affine F σ) :
    holds (insert (p * a.polynomial + q * b.polynomial) A) (s+3) := by
  obtain ⟨n,g,hn,hg⟩ := h
  obtain ⟨i,rfl⟩ := hg p (by simp [l])
  obtain ⟨j,rfl⟩ := hg q (by simp [r])
  refine ⟨n+1,g.snoc [(i,a),(j,b)],?_,?_⟩
  · simp only [Rows.edgeCount,List.length_cons,List.length_nil]
    omega
  intro x hx
  have or : x = g.values i * a.polynomial + g.values j * b.polynomial ∨
      x ∈ insert 0 (insert 1 A) := by simp only [Set.mem_insert_iff] at *; tauto
  rcases or with rfl|h
  · exact ⟨Fin.last _,by simp only [Rows.values,Fin.lastCases_last]; simp⟩
  · obtain ⟨k,rfl⟩ := hg x h
    exact ⟨k.castSucc,by simp only [Rows.values,Fin.lastCases_castSucc]⟩

def machine (F σ : Type) [Field F] [Fintype σ] : Machine F σ .abp where
  Holds := holds
  start := by
    refine ⟨2,.snoc .source [],le_rfl,?_⟩
    intro x hx
    simp only [Set.mem_insert_iff,Set.notMem_empty,or_false] at hx
    rcases hx with rfl|rfl
    · exact ⟨Fin.last 1,by simp only [Rows.values,Fin.lastCases_last]; simp⟩
    · exact ⟨(0 : Fin 1).castSucc,by simp only [Rows.values,Fin.lastCases_castSucc]⟩
  mono h sub le := shrink h (Set.insert_subset_insert (Set.insert_subset_insert sub)) le
  zero h := shrink h (by intro x hx; simp only [Set.mem_insert_iff] at *; tauto) le_rfl
  one h := shrink h (by simp) le_rfl
  plus h l r := by simpa using pair h l r (.ofScalar 1) (.ofScalar 1)
  minus h l r := by simpa [sub_eq_add_neg] using pair h l r (.ofScalar 1) (.ofScalar (-1))
  times no := (no rfl).elim
  scale c h l := by simpa using pair h l l (.ofScalar c) (.ofScalar 0)
  var x h l := by simpa using pair h l l (.ofVariable x) (.ofScalar 0)

end Branch

theorem abp (h : Build .abp ∅ s p) : HasABP (2+3*s) p := by
  obtain ⟨n,g,hn,hg⟩ := (show Branch.holds {p} (2+3*s) from finish (Branch.machine F σ) h)
  obtain ⟨i,hi⟩ := hg p (by simp)
  exact ⟨⟨n,g,i⟩,hi,hn⟩

end Build
end TensorFrontier
