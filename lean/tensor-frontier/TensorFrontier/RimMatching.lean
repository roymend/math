import TensorFrontier.CubicNetwork

/-!
# A cubic graph given by a cycle cover and a matching

We count each edge with its multiplicity. The two neighbours in a
2-cycle account for two edges. No loops will be used.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity

variable {V : Type}

theorem swap_bit (a b : Bool) : bit a b = bit b a := by
  cases a <;> cases b <;> rfl

theorem bit_path (a b c : Bool) : bit a c ≤ bit a b + bit b c := by
  cases a <;> cases b <;> cases c <;> norm_num [bit]

theorem bit_le (a b : Bool) : bit a b ≤ 1 := by
  unfold bit; split <;> norm_num

structure Band (V : Type) where
  next : Perm V
  jump : V → V
  circle : ∀ v, next v ≠ v
  twice : Function.Involutive jump
  opposite : ∀ v, jump v ≠ v

namespace Band
variable (G : Band V)

def link : Port V → Port V
  | (v,0) => (G.next v,1)
  | (v,1) => (G.next.symm v,0)
  | (v,2) => (G.jump v,2)

def graph : Network V where
  mate := G.link
  back := by
    rintro ⟨v,i⟩
    fin_cases i <;> simp [link,G.twice v]
  other := by
    rintro ⟨v,i⟩
    fin_cases i
    · exact G.circle v
    · change G.next.symm v ≠ v
      rw [Ne, Equiv.symm_apply_eq]
      exact (G.circle v).symm
    · exact G.opposite v

theorem price [Fintype V] (c : V → Bool) :
    G.graph.value c =
      (∑ v, bit (c v) (c (G.next v))) + (∑ v, bit (c v) (c (G.jump v))) / 2 := by
  have turn : (∑ v, bit (c v) (c (G.next.symm v))) =
      ∑ v, bit (c v) (c (G.next v)) := by
    rw [← Equiv.sum_comp G.next (fun v => bit (c v) (c (G.next.symm v)))]
    apply sum_congr rfl
    intro v _
    rw [symm_apply_apply,swap_bit]
  simp only [Network.value, Network.score, Fin.sum_univ_three, cut, Network.dst,
    graph, link, sum_add_distrib, turn]
  ring

end Band

end TensorFrontier.Cubic.Parity
