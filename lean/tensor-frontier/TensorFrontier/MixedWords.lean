import TensorFrontier.BlockNames
import TensorFrontier.MatchingLabels

/-!
# A full-support weighted sum on a pair of words

A permutation in which a color has no exceptional slot contributes
zero. In all other surviving permutations a unique word on each
side records the exceptional slots. Every pair of words occurs.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj.Saturated

open MvPolynomial
variable {X Y σ F : Type} [Fintype X] [Fintype Y] [Field F]
  {M : X → Y → Bool} {k q : ℕ} (A : Side M k q) (B : Side (Function.swap M) k q)

def selected (M : X → Y → Bool) (L : List (Mask X Y)) :=
  univ.filter fun p : Shuffle X Y => Chosen M L (permuted M p)

def Picks (N : X → Y → Bool) (a b : Fin k → Fin q) :=
  One A B N a ∧ One B A (Function.swap N) b

def count (a b : Fin k → Fin q) : ℕ :=
  ((selected M (masks A B)).filter fun p => Picks A B (permuted M p) a b).card

theorem positive (a b : Fin k → Fin q) : 0 < count A B a b := by
  have u : A.Fixes (A.place a) := A.fixes _
  have v : B.Fixes (B.place b) := B.fixes _
  exact card_pos.mpr ⟨(A.place a,B.place b),mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_univ _,active_match u v⟩,A.produces B a v,B.produces A b u⟩⟩

variable (N : X → Y → Bool) (T : Table k q σ F)

def block (i j : Fin k) :=
  ∑ u : Fin q, ∑ v : Fin q,
    if marked A B N (A.pos i u) ∧ marked B A (Function.swap N) (B.pos j v)
      then T (i,u) (j,v) else 0

def allBlocks := ∏ p : Pair k, block A B N T p.1 p.2

theorem one_eval {a b} (h : Picks A B N a b) :
    allBlocks A B N T = target T a b := by
  refine prod_congr rfl fun ⟨i,j⟩ _ => ?_
  have u := h.1 i
  have v := h.2 j
  simp only [block,u,v,ite_and]
  simp

theorem surviving (h : Chosen M (masks A B) N) (o : Fin k)
    (nz : allBlocks A B N T ≠ 0) : ∃ a b, Picks A B N a b := by
  obtain ⟨_,l,r⟩ := (chosen_iff A B N).mp h
  have row (i) : ∃ u, marked A B N (A.pos i u) := by
    by_contra! no
    apply nz
    exact prod_eq_zero (mem_univ (i,o)) (by simp [block,no])
  have col (j) : ∃ v, marked B A (Function.swap N) (B.pos j v) := by
    by_contra! no
    apply nz
    exact prod_eq_zero (mem_univ (o,j)) (by simp [block,no])
  obtain ⟨a,ha⟩ := spread A B N (correct_count A B N l) row
  obtain ⟨b,hb⟩ := spread B A _ (correct_count B A _ r) col
  exact ⟨a,b,ha,hb⟩

theorem unique_pick {a b a' b'} (h : Picks A B N a b) (e : Picks A B N a' b') :
    a = a' ∧ b = b' :=
  ⟨funext fun i => (e.1 i _).mp ((h.1 i _).mpr rfl),
   funext fun i => (e.2 i _).mp ((h.2 i _).mpr rfl)⟩

theorem split_words (h : Chosen M (masks A B) N) (o : Fin k) :
    allBlocks A B N T = ∑ a, ∑ b, if Picks A B N a b then target T a b else 0 := by
  by_cases live : ∃ a b, Picks A B N a b
  · obtain ⟨a,b,p⟩ := live
    have test (u v) : Picks A B N u v ↔ u = a ∧ v = b :=
      ⟨fun e => unique_pick A B N e p,by rintro ⟨rfl,rfl⟩;exact p⟩
    simp only [test,ite_and]
    simpa using one_eval A B N T p
  have e := not_ne_iff.mp (mt (surviving A B N T h o) live)
  push Not at live
  simp [e,live]

theorem collect (o : Fin k) :
    (∑ p ∈ selected M (masks A B), allBlocks A B (permuted M p) T) =
    ∑ a, ∑ b, C (count A B a b : F) * target T a b := by
  trans ∑ p ∈ selected M (masks A B), ∑ a, ∑ b,
    if Picks A B (permuted M p) a b then target T a b else 0
  · exact sum_congr rfl fun p h => split_words A B _ T (mem_filter.mp h).2 o
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [← sum_filter,sum_const,nsmul_eq_mul,count,map_natCast]

end TensorFrontier.Hom.Inj.Saturated
