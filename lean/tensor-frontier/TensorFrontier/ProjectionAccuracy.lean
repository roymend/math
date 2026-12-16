import TensorFrontier.JointTolerance
import TensorFrontier.ProjectionGap

/-!
# Hardness for simultaneous error guarantees

The promise is robust to the larger of the numerical relative
tolerance and any specified sublinear additive tolerance. The
thresholds and the output words have the same format as before.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity.Projection

open Hardness Girth Words
variable (F : Type*) [Field F] (m : Measure) (δ : ℕ → ℝ)

def triangle : Problem (Symbol (Port Node)) :=
  Joint Node F m triangles Network.decideHigh (1/10000) δ

def atGirth (g : ℕ) : Problem (Symbol (Port (Block (State g)))) :=
  Joint _ F m (sparse g) (Girth.test (State g)) (tolerance (State g)) δ

theorem short_map {N : ℕ} (bound : ∀ t : ℕ, N ≤ t → δ t ≤ 1/10000 * t)
    (w : List (Symbol (Fin 3))) (b : Bool) (h : Large shortCut N w b) :
    triangle F m δ (w.map (Hardness.convert smallRule.letter)) b := by
  have base := triangle_transfer F m w b h.1
  obtain ⟨⟨n,p,G,t,hn,_,_,rfl,_⟩,big⟩ := h
  rw [count_size] at big
  rw [small_word] at base ⊢
  have : NeZero n := ⟨hn.ne'⟩
  have : Nonempty Node := ⟨.terminal 0⟩
  exact strengthen Node F m _ _ _ δ G.inflate (by norm_num) big bound
    ((small_value F m G).trans G.cut_eq.symm) base

theorem long_map {g N : ℕ} (hg : 0 < g)
    (bound : ∀ t : ℕ, N ≤ t → δ t ≤ tolerance (State g) * t)
    (w : List (Symbol (Fin 3))) (b : Bool) (h : Large longCut N w b) :
    atGirth F m δ g (w.map (Hardness.convert (largeRule (graph g)).letter)) b := by
  have base := girth_transfer F m hg w b h.1
  obtain ⟨⟨n,p,G,t,hn,_,_,rfl,_⟩,big⟩ := h
  rw [count_size] at big
  rw [large_word] at base ⊢
  have : NeZero n := ⟨hn.ne'⟩
  have : Nonempty (Block (State g)) := ⟨.inl (.terminal 0)⟩
  let H := Girth.replace G (graph g)
  have eq := exact_value G (graph g) (Words.simple hg) F (enumeration _)
    (m.objective H F (enumeration _))
  exact strengthen _ F m _ _ _ δ H (positive _) big bound
    (eq.trans (Girth.cut_eq G (graph g)).symm) base

theorem accuracy (source : LabelCoverInput) (budget : Budget δ) :
    DisjointAnswers (triangle F m δ) ∧ NPHard (triangle F m δ) ∧
    ∀ g > 0, DisjointAnswers (atGirth F m δ g) ∧ NPHard (atGirth F m δ g) := by
  obtain ⟨N,bound⟩ := budget (1/10000) (by norm_num)
  have hs := large_hard (parity source) shortCut (by norm_num [shortCut]) N
  refine ⟨joint_unique _ _ _ _ _ _ _ (by norm_num),
    hs.map _ (short_map F m δ bound),?_⟩
  intro g hg
  obtain ⟨L,cap⟩ := budget _ (positive (State g))
  have hl := large_hard (parity source) longCut (by norm_num [longCut]) L
  exact ⟨joint_unique _ _ _ _ _ _ _ (positive _),hl.map _ (long_map F m δ hg cap)⟩

theorem additive (source : LabelCoverInput) (η : ℝ) :
    DisjointAnswers (triangle F m (fun _ => η)) ∧ NPHard (triangle F m (fun _ => η)) ∧
    ∀ g > 0, DisjointAnswers (atGirth F m (fun _ => η) g) ∧
      NPHard (atGirth F m (fun _ => η) g) :=
  accuracy F m _ source (fixed_budget η)

end TensorFrontier.Cubic.Parity.Projection
