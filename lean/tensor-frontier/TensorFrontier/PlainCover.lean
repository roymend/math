import TensorFrontier.GameValidity

/-!
# The source promise with no padding parameters

We use Cohen-Addad, Karthik and Lee, Johnson Coverage Hypothesis,
SODA 2022, Theorem A.5 (Theorem A.8 of the full version), at
soundness 1/250000. The only input is the edge table and its size.
The polynomial-time conversion to each padded table is proved here.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity.Projection

open Hardness Tabulate

abbrev LetterOf (D k : ℕ) := Raw (View D (Fin (k+1)) (Fin (k+1)))

def cover (D k : ℕ) : Problem (LetterOf D k) := fun w h =>
  ∃ (n : ℕ) (G : Game D n (Fin (k+1)) (Fin (k+1))), 0 < n ∧
    w = G.raw ∧ (if h then G.perfect else G.small)

local instance finiteSource (D k : ℕ) : Finite (LetterOf D k) :=
  Fintype.finite inferInstance

/-- Ordinary bounded-degree Label Cover in the incidence table encoding. -/
def BoundedCover := ∃ D k : ℕ, NPHard (cover D k)

theorem constant_scale {u : ℚ} (hu : 0 < u) :
    ∃ a d : ℕ, (u:ℝ) = ((a:ℝ)+1)/(d+1) := by
  have num : 0 < u.num := Rat.num_pos.mpr hu
  have den := u.den_pos
  refine ⟨u.num.toNat-1,u.den-1,?_⟩
  rw [Rat.cast_def]
  congr 1
  · exact_mod_cast (show u.num = ((u.num.toNat - 1:ℕ) : ℤ) + 1 by omega)
  · exact_mod_cast (show u.den = (u.den - 1) + 1 by omega)

section
variable {X Y : Type} [Fintype X] [Fintype Y] (D : ℕ)

def rawProblem (X Y : Type) : Problem (Raw (View D X Y)) := fun w h =>
  ∃ (n : ℕ) (G : Game D n X Y), 0 < n ∧ w = G.raw ∧ (if h then G.perfect else G.small)

def expandedProblem (X Y : Type) (a b c : ℕ) (u : ℚ) : Problem (GameLetter D X Y a b c) :=
  fun w h => ∃ (n : ℕ) (G : Game D n X Y) (p : Parameter),
    0 < n ∧ w = G.word a b c p ∧ low p = (u:ℝ)*n ∧ (if h then G.perfect else G.small)

theorem precompute [Finite (Raw (View D X Y))] {a b c : ℕ}
    [Finite (GameLetter D X Y a b c)] (hard : NPHard (rawProblem D X Y))
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) {u : ℚ} (hu : 0 < u) :
    NPHard (expandedProblem D X Y a b c u) := by
  obtain ⟨h,d,scale⟩ := constant_scale hu
  refine NPHard.post (P := rawProblem D X Y) (Q := expandedProblem D X Y a b c u)
    hard (machine h d (addresses a b c) Game.tile) (2*(addresses a b c).length+2) 1 ?_
  rintro _ ans ⟨n,G,hn,rfl,good⟩
  refine ⟨G.word a b c (Game.param h d n),⟨n,G,Game.param h d n,hn,rfl,?_,good⟩,
    G.expand_time a b c h d ha hb hc⟩
  rw [Game.scaled h d hn,scale]

end

theorem cover_unique (D k : ℕ) : DisjointAnswers (cover D k) := by
  rintro w b c ⟨n,G,hn,rfl,p⟩ ⟨m,H,hm,e,t⟩
  cases b <;> cases c
  · rfl
  · exact (Game.incompatible H G hm e.symm t p).elim
  · exact (Game.incompatible G H hn e p t).elim
  · rfl

end TensorFrontier.Cubic.Parity.Projection
