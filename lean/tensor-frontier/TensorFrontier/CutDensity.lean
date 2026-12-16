import TensorFrontier.CubicNetwork

/-!
# Every local maximum in a cubic graph cuts at least n edges

Flipping one vertex changes its value by the sum of three signed
gains, even with parallel edges. Thus at least two of the three
incident ports cross. The proof does not use bipartiteness.
-/
noncomputable section
open Finset
open scoped BigOperators Classical
namespace TensorFrontier.Cubic

variable {V W : Type} {d : V → V → ℝ} {u v x y z P Q : V}

namespace Network
variable (G : Network V)

variable [Fintype V]

def flip (c : V → Bool) (a x : V) := if a = x then !c x else c x

def delta (c : V → Bool) (a : V) (p : Port V) :=
  if a = p.1 then 1-2*cut c p.1 (G.mate p).1 else 0

omit [Fintype V] in
theorem port_delta (c : V → Bool) (a : V) (p : Port V) :
    cut (flip c a) p.1 (G.mate p).1 =
      cut c p.1 (G.mate p).1 + G.delta c a p + G.delta c a (G.mate p) := by
  have ne := G.other p
  unfold cut flip delta
  rw [G.back p]
  unfold cut
  by_cases left : a = p.1
  · subst a
    cases c p.1 <;> cases c (G.mate p).1 <;> norm_num [ne.symm,bit]
  by_cases right : a = (G.mate p).1
  · subst a
    cases c p.1 <;> cases c (G.mate p).1 <;> norm_num [ne,bit]
  simp [left,right]

theorem gain (c : V → Bool) (a : V) :
    G.value (flip c a) = G.value c + (3 - 2 * ∑ i, cut c a (G.dst a i)) := by
  have step (v : V) (i : Fin 3) : cut (flip c a) v (G.dst v i) =
      cut c v (G.dst v i) + G.delta c a (v,i) + G.delta c a (G.mate (v,i)) :=
    G.port_delta c a (v,i)
  have single : (∑ v, ∑ i, G.delta c a (v,i)) = 3-2*∑ i, cut c a (G.dst a i) := by
    rw [sum_eq_single a]
    · simp [delta,dst,sum_sub_distrib,mul_sum]
    · intro v _ ne
      simp [delta,Ne.symm ne]
    · simp
  unfold value score
  simp_rw [step]
  simp only [sum_add_distrib]
  rw [G.reverse (G.delta c a),single]
  ring

theorem two_bits (a b c e : Bool)
    (h : (3:ℝ) ≤ 2*(bit a b + bit a c + bit a e)) :
    2 ≤ bit a b + bit a c + bit a e := by
  cases a <;> cases b <;> cases c <;> cases e <;> norm_num [bit] at *

theorem local_optimum (a : V) :
    2 ≤ ∑ i, cut G.best a (G.dst a i) := by
  have bound := G.cut_le (flip G.best a)
  rw [gain,maxCut] at bound
  rw [Fin.sum_univ_three] at bound ⊢
  exact two_bits _ _ _ _ (by unfold cut at bound;linarith only [bound])

theorem dense : (Fintype.card V:ℝ) ≤ G.maxCut := by
  have bound := sum_le_sum (s := univ) (fun v _ => G.local_optimum v)
  rw [sum_const,card_univ,nsmul_eq_mul] at bound
  unfold maxCut value score
  linarith only [bound]

end Network

end TensorFrontier.Cubic
