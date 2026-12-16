import TensorFrontier.TransferRatio
import TensorFrontier.RandomReduction

/-!
# Deterministic hardness under any positive constant gap for cubic Max-Cut

This version does not require a numerical hardness factor or a choice
of amplifiers. See Alimonti and Kann, Theoretical Computer Science 237
(2000), §4, Theorems 4.1 and 4.2 and the extension to regular graphs on
page 133. The precise gap premise is visible in the final statement.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Hardness

open Girth Words
variable (F : Type*) [Field F] (m : Measure) {g : ℕ} (k : ℕ)

def generalTriangle :=
  Target Node F m triangles (trial k 30) (slack k 30)

def generalGirth (g : ℕ) :=
  let c := overhead (State g)
  Target _ F m (sparse g) (trial k c) (slack k c)

theorem general_triangle_map (w : List (Symbol (Fin 3))) (b : Bool) (h : FixedSource k w b) :
    generalTriangle F m k (w.map (convert smallRule.letter)) b := by
  obtain ⟨n,p,G,hn,rfl,bounds⟩ := h
  have : NeZero n := ⟨hn.ne'⟩
  refine ⟨n,p,G.inflate,hn,small_word G p,G.simple,G.triangle_free,?_⟩
  rw [small_value F m G,Network.result,Fintype.card_fin]
  have hu := G.dense
  rw [Fintype.card_fin] at hu
  exact preserved k (by norm_num) hu bounds

theorem general_girth_map (hg : 0 < g) (w : List (Symbol (Fin 3))) (b : Bool)
    (h : FixedSource k w b) :
    generalGirth F m k g (w.map (convert (largeRule (graph g)).letter)) b := by
  obtain ⟨n,p,G,hn,rfl,bounds⟩ := h
  have : NeZero n := ⟨hn.ne'⟩
  let D := graph g
  let H := Girth.replace G D
  refine ⟨n,p,H,hn,large_word G D p,Girth.simple G D (Words.simple hg),
    high G (Words.rising hg),?_⟩
  have eq := exact_value G D (Words.simple hg) F (enumeration _)
    (m.objective H F (enumeration _))
  rw [eq,result,Fintype.card_fin]
  have hu := G.dense
  rw [Fintype.card_fin] at hu
  exact preserved k (overhead_ge _) hu bounds

/-- One source gap works for all fields, all seven objectives and all
fixed girth bounds. Only the target tolerance changes with the girth. -/
theorem any_constant_gap (hard : ∃ k, NPHard (FixedSource k)) :
    ∃ k, 0 < slack k 30 ∧
      DisjointAnswers (generalTriangle F m k) ∧ NPHard (generalTriangle F m k) ∧
      ∀ g > 0, 0 < slack k (overhead (State g)) ∧
        DisjointAnswers (generalGirth F m k g) ∧ NPHard (generalGirth F m k g) := by
  obtain ⟨k,h⟩ := hard
  have ht := slack_pos k (show (0:ℝ) ≤ 30 by norm_num)
  refine ⟨k,ht,target_disjoint _ _ _ _ ht,h.map _ (general_triangle_map F m k),?_⟩
  intro g hg
  have hl := slack_pos k (overhead_ge (State g))
  exact ⟨hl,target_disjoint _ _ _ _ hl,h.map _ (general_girth_map F m k hg)⟩

end TensorFrontier.Cubic.Hardness
