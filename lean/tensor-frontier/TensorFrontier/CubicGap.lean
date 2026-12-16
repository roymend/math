import TensorFrontier.CubicRanks
import TensorFrontier.CutDensity

/-!
# The local reduction and the numerical approximation gap

Berman and Karpinski, *Efficient Amplifiers and Bounded Degree
Optimization*, ECCC TR01-053, Theorem 10 and the preceding gap
reduction on page 13, give the cubic Max-Cut hardness input. We
use ε = 1/10000 there. The theorems here prove the local graph
transformation and the separation of the two possible answers.
No complexity-theoretic premise is declared in the Lean environment.
-/
open Finset
open scoped BigOperators Classical
namespace TensorFrontier.Cubic

variable {V W : Type} {d : V → V → ℝ} {u v x y z P Q : V}

open Node

inductive Query (V : Type)
  | fixed (p : Port (V × Node))
  | read (p : Port V)

def query (p : Port (V × Node)) : Query V :=
  match p with
  | ((v,terminal i),0) => .read (v,i)
  | _ => .fixed (rewire id p)

def answer (A : Port V → Port V) : Query V → Port (V × Node)
  | .fixed p => p
  | .read z => let t := A z; ((t.1,terminal t.2),0)

/-- Each output port is fixed or uses a single source matching entry. -/
theorem local_reduction (A : Port V → Port V) (p : Port (V × Node)) :
    rewire A p = answer A (query p) := by
  obtain ⟨⟨v,n⟩,i⟩ := p
  cases n <;> fin_cases i <;> rfl

noncomputable section

def Relative (a v : ℝ) := |a-v| ≤ (1/10000)*v
def ratio : ℝ := 152/151 - 1/10000

theorem gap_constants :
    (0:ℝ) < 1/10000 ∧ (1:ℝ)/10000 < 1/302 ∧ 10031/9969 < ratio := by
  norm_num [ratio]

namespace Network
variable (G : Network V)

variable [Fintype V] {a low v : ℝ}

def subtract (m : ℕ) (a : ℝ) := a - 30*m
def decideHigh (m : ℕ) (a low : ℝ) := 10031*low < 10000*subtract m a

theorem relative (eq : v = G.result) (est : Relative a v) :
    |subtract (Fintype.card V) a - G.maxCut| ≤ (31/10000)*G.maxCut := by
  subst v
  unfold Relative result at est
  rw [subtract,sub_sub]
  exact est.trans (by linarith only [G.dense])

theorem distinguish (eq : v = G.result) (est : Relative a v) (pos : 0 < low) :
    (G.maxCut ≤ low → ¬decideHigh (Fintype.card V) a low) ∧
    (ratio*low ≤ G.maxCut → decideHigh (Fintype.card V) a low) := by
  have both := abs_le.mp (G.relative eq est)
  unfold decideHigh
  constructor
  · intro small
    linarith only [small,both.2]
  intro large
  unfold ratio at large
  linarith only [pos,large,both.1]

/-- Any of the three geometric or combinatorial objectives and any of
the four rank objectives admits the same gap reduction. -/
theorem gap [Nonempty V] {n : ℕ} (F : Type*) [Field F] (e : Fin n ≃ V × Node)
    (objective :
      v = G.inflate.maxCut ∨ v = G.inflate.kappa ∨ v = G.inflate.kappaP ∨
      v = G.inflate.exponent F e ∨
      v = Relax.rate (Relax.supportRank (G.inflate.tensor F e)) ∨
      v = Relax.rate (Relax.borderRank (G.inflate.tensor F e)) ∨
      v = Relax.rate (Relax.borderSupportRank (G.inflate.tensor F e)))
    (est : Relative a v) (pos : 0 < low) :
    (G.maxCut ≤ low → ¬decideHigh (Fintype.card V) a low) ∧
    (ratio*low ≤ G.maxCut → decideHigh (Fintype.card V) a low) := by
  apply G.distinguish _ est pos
  obtain ⟨h₁,h₂,h₃,h₄⟩ := G.rank_exponents F e
  rcases objective with h|h|h|h|h|h|h
  · exact h.trans G.cut_eq
  · exact h.trans G.cat_eq
  · exact h.trans G.ptolemy_eq
  · exact h.trans h₁
  · exact h.trans h₂
  · exact h.trans h₃
  · exact h.trans h₄

end Network
end

end TensorFrontier.Cubic
