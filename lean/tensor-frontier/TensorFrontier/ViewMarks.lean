import TensorFrontier.PairViews

/-!
# Decoding parity incidence from a pair of game edges
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity.Projection

namespace Game
variable {D n : ℕ} {X Y : Type} [Fintype X] [Fintype Y] (G : Game D n X Y)

def leftEntry : (Σ i, Bounded.Rank (G.dst.degree i)) →
    Cube Y × LeftTag X Y → G.equations.Entries
  | ⟨i,b⟩,(x,t) =>
    ⟨Sum.inl (i,x),localIndex leftBound (G.dst.degree i) (b,t)⟩

def rightEntry : (Σ i, Bounded.Rank (G.src.degree i)) →
    Cube X × RightTag X Y → G.equations.Entries
  | ⟨i,b⟩,(x,t) =>
    ⟨Sum.inr (i,x),localIndex rightBound (G.src.degree i) (b,t)⟩

theorem leftInfo (i j) (x y) :
    G.equations.mark (G.leftEntry i x) (G.leftEntry j y) =
      widenMark leftBound x y (G.dst.pairInfo i j) := by
  obtain ⟨p,i⟩ := i
  obtain ⟨q,j⟩ := j
  obtain ⟨x,t⟩ := x
  obtain ⟨y,u⟩ := y
  by_cases d : q = p
  · subst q
    by_cases h : y = x
    · subst y; simp [leftEntry,Bounded.mark,equations,Variables,Endpoints.pairInfo,widenMark]
      exact ⟨rfl,HEq.rfl⟩
    · simp [leftEntry,Bounded.mark,equations,Variables,Endpoints.pairInfo,widenMark,h]
  · simp [leftEntry,Bounded.mark,equations,Variables,Endpoints.pairInfo,widenMark,d]

theorem rightInfo (i j) (x y) :
    G.equations.mark (G.rightEntry i x) (G.rightEntry j y) =
      widenMark rightBound x y (G.src.pairInfo i j) := by
  obtain ⟨p,i⟩ := i
  obtain ⟨q,j⟩ := j
  obtain ⟨x,t⟩ := x
  obtain ⟨y,u⟩ := y
  by_cases d : q = p
  · subst q
    by_cases h : y = x
    · subst y; simp [rightEntry,Bounded.mark,equations,Variables,Endpoints.pairInfo,widenMark]
      exact ⟨rfl,HEq.rfl⟩
    · simp [rightEntry,Bounded.mark,equations,Variables,Endpoints.pairInfo,widenMark,h]
  · simp [rightEntry,Bounded.mark,equations,Variables,Endpoints.pairInfo,widenMark,d]

end Game

end TensorFrontier.Cubic.Parity.Projection
