import TensorFrontier.CutPromise

/-!
# Uniform transfer of the cubic Max-Cut hardness theorem

The numerical threshold uses Berman and Karpinski, Efficient Amplifiers
and Bounded Degree Optimization, ECCC TR01-053, p. 13, Theorem 10
and the preceding gap argument with ε = 1/10000. Their Eq-reductions
on p. 9 permit randomness. The last two results here explicitly require
the deterministic source promise. See RandomReduction for the randomized
version, FixedGap for any deterministic gap, and REFERENCES.md.

The letter maps and the transfer for any binary language are proved
here. The NP-hardness of the source itself is a hypothesis.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Hardness

open Girth Words
variable {n : ℕ}
  (F : Type*) [Field F] (m : Measure) {g : ℕ}

def triangles : Class Node := fun _ K => K.TriangleFree

def sparse (g : ℕ) : Class (Block (State g)) :=
  fun _ K => g ≤ (underlying K).egirth

def TriangleProblem : Problem (Symbol (Port Node)) :=
  Target Node F m triangles Network.decideHigh (1/10000)

def GirthProblem (g : ℕ) : Problem (Symbol (Port (Block (State g)))) :=
  Target _ F m (sparse g) (test (State g)) (tolerance (State g))

theorem triangle_unique : DisjointAnswers (TriangleProblem F m) :=
  target_disjoint _ _ _ _ (by norm_num)

theorem girth_unique (g : ℕ) : DisjointAnswers (GirthProblem F m g) :=
  target_disjoint _ _ _ _ (positive _)

theorem small_value (G : Network (Fin n)) [NeZero n] :
    m.price G.inflate F (enumeration _) = G.result := by
  have h := m.objective G.inflate F (enumeration _)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := G.rank_exponents F (enumeration _)
  rcases h with e|e|e|e|e|e|e
  · exact e.trans G.cut_eq
  · exact e.trans G.cat_eq
  · exact e.trans G.ptolemy_eq
  · exact e.trans h₁
  · exact e.trans h₂
  · exact e.trans h₃
  · exact e.trans h₄

theorem triangle_map (w : List (Symbol (Fin 3))) (b : Bool) (h : Source w b) :
    TriangleProblem F m (w.map (convert smallRule.letter)) b := by
  obtain ⟨n,p,G,hn,rfl,bounds⟩ := h
  have : NeZero n := ⟨hn.ne'⟩
  refine ⟨n,p,G.inflate,hn,small_word G p,G.simple,G.triangle_free,?_⟩
  rw [small_value F m G]
  constructor
  · exact add_nonneg (by positivity) ((Nat.cast_nonneg _).trans G.dense)
  intro a ha
  have gap := G.distinguish rfl ha (low_pos p)
  rw [Fintype.card_fin] at gap
  cases b
  · simpa using gap.1 bounds
  · simpa using gap.2 bounds

theorem girth_map (hg : 0 < g) (w : List (Symbol (Fin 3))) (b : Bool) (h : Source w b) :
    GirthProblem F m g (w.map (convert (largeRule (graph g)).letter)) b := by
  obtain ⟨n,p,G,hn,rfl,bounds⟩ := h
  have : NeZero n := ⟨hn.ne'⟩
  let D := graph g
  let H := Girth.replace G D
  refine ⟨n,p,H,hn,large_word G D p,Girth.simple G D (Words.simple hg),
    high G (Words.rising hg),?_⟩
  have eq := exact_value G D (Words.simple hg) F (enumeration _)
    (m.objective H F (enumeration _))
  rw [eq]
  constructor
  · exact add_nonneg (mul_nonneg (overhead_ge _) (Nat.cast_nonneg _))
      ((Nat.cast_nonneg _).trans G.dense)
  intro a ha
  have gap := separate G (State g) rfl ha (low_pos p)
  rw [Fintype.card_fin] at gap
  cases b
  · simpa using gap.1 bounds
  · simpa using gap.2 bounds

theorem triangle_hard (bk : NPHard Source) : NPHard (TriangleProblem F m) :=
  bk.map _ (triangle_map F m)

theorem girth_hard (bk : NPHard Source) (hg : 0 < g) : NPHard (GirthProblem F m g) :=
  bk.map _ (girth_map F m hg)

end TensorFrontier.Cubic.Hardness
