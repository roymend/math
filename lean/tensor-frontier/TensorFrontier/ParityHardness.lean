import TensorFrontier.ParityThreshold

/-!
# Numerical hardness from bounded occurrence parity

The twelve-checker construction needs no graph existence assumption.
The comparison and the letter map are deterministic. The stated
complexity premise is Håstad's four-query hardness result with the
bounded occurrences from its proof, using our input encoding.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity

open Hardness Girth Words
variable (F : Type*) [Field F] (m : Measure)

theorem triangle_transfer (w : List (Symbol (Fin 3))) (b : Bool) (h : Sized shortCut w b) :
    TriangleProblem F m (w.map (Hardness.convert smallRule.letter)) b := by
  obtain ⟨n,p,G,t,hn,ht,size,rfl,hp,bounds⟩ := h
  have : NeZero n := ⟨hn.ne'⟩
  refine ⟨n,p,G.inflate,hn,small_word G p,G.simple,G.triangle_free,?_⟩
  rw [small_value F m G]
  constructor
  · exact add_nonneg (by positivity) ((Nat.cast_nonneg _).trans G.dense)
  intro a ha
  rw [hp]
  rw [Network.result,Fintype.card_fin] at ha
  exact short_compare b ht size bounds ha

theorem girth_transfer {g : ℕ} (hg : 0 < g)
    (w : List (Symbol (Fin 3))) (b : Bool) (h : Sized longCut w b) :
    GirthProblem F m g (w.map (Hardness.convert (largeRule (graph g)).letter)) b := by
  obtain ⟨n,p,G,t,hn,ht,_,rfl,hp,bounds⟩ := h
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
  have gap := estimate G (State g) rfl ha
  rw [Fintype.card_fin] at gap
  rw [hp]
  exact long_compare b ht bounds gap

theorem Bounded.numerical (pcp : Bounded.HastadInput) :
    DisjointAnswers (TriangleProblem F m) ∧ NPHard (TriangleProblem F m) ∧
    ∀ g > 0, DisjointAnswers (GirthProblem F m g) ∧ NPHard (GirthProblem F m g) := by
  have hs := sized_hard pcp shortCut (by norm_num [shortCut])
  have hl := sized_hard pcp longCut (by norm_num [longCut])
  exact ⟨triangle_unique _ _,hs.map _ (triangle_transfer F m),
    fun g hg => ⟨girth_unique _ _ _,hl.map _ (girth_transfer F m hg)⟩⟩

end TensorFrontier.Cubic.Parity
