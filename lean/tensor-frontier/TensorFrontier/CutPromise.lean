import TensorFrontier.PortSchemes
import TensorFrontier.PlugGap

/-!
# Explicit promise problems for relative approximation

A target instance gives a graph and a rational threshold parameter.
It is a yes or no instance when every estimate in the prescribed
relative-error interval gives that answer to a fixed comparison.
Each objective is a separate problem, including the rank exponent
alone. Neither the value nor an optimizing witness is part of the word.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Hardness

open Relax Girth
variable {n : ℕ} {B : Type}

def Source : Problem (Symbol (Fin 3)) := fun w ans =>
  ∃ (n : ℕ) (p : Parameter) (G : Network (Fin n)), 0 < n ∧
    w = encode p (matrix G) ∧
    (if ans then ratio * low p ≤ G.maxCut else G.maxCut ≤ low p)

theorem separation (p : Parameter) : low p < ratio * low p := by
  unfold ratio
  linarith only [low_pos p]

theorem source_disjoint : DisjointAnswers Source := by
  rintro w b c ⟨n,p,G,_,e,h⟩ ⟨m,q,H,_,f,k⟩
  obtain ⟨rfl,rfl⟩ := matching (e.symm.trans f)
  have eq := matrix_inj _ _ (matching_data (e.symm.trans f))
  subst H
  cases b <;> cases c <;> first | rfl | simp only [Bool.false_eq_true,↓reduceIte] at h k
  · exact ((separation p).not_ge (k.trans h)).elim
  · exact ((separation p).not_ge (h.trans k)).elim

inductive Measure
  | cut
  | cat
  | ptolemy
  | rank
  | support
  | border
  | both

def Measure.price (m : Measure) {Y : Type} [Fintype Y] (H : Network Y)
    (F : Type*) [Field F] (e : Fin n ≃ Y) : ℝ :=
  match m with
  | .cut => H.maxCut
  | .cat => H.kappa
  | .ptolemy => H.kappaP
  | .rank => H.exponent F e
  | .support => rate (supportRank (H.tensor F e))
  | .border => rate (borderRank (H.tensor F e))
  | .both => rate (borderSupportRank (H.tensor F e))

theorem Measure.objective (m : Measure) {Y : Type} [Fintype Y] (H : Network Y)
    (F : Type*) [Field F] (e : Fin n ≃ Y) :
    Objective H F e (m.price H F e) := by
  cases m <;> simp [Objective,price]

def enumeration (Y : Type) [Fintype Y] : Fin (Fintype.card Y) ≃ Y :=
  (Fintype.equivFin Y).symm

abbrev Comparison := ℕ → ℝ → ℝ → Prop

def Robust (cmp : Comparison) (n : ℕ) (p : Parameter) (ε b : ℝ) (ans : Bool) :=
  0 ≤ b ∧ ∀ a : ℝ, |a-b| ≤ ε * b → (cmp n a (low p) ↔ ans = true)

theorem robust_unique {cmp : Comparison} {p : Parameter} {ε b : ℝ} {x y : Bool}
    (pos : 0 < ε) (h : Robust cmp n p ε b x) (k : Robust cmp n p ε b y) : x = y := by
  have he : |b-b| ≤ ε*b := by
    rw [sub_self,abs_zero]
    exact mul_nonneg pos.le h.1
  exact Bool.eq_iff_iff.mpr ((h.2 b he).symm.trans (k.2 b he))

abbrev Class (B : Type) := ∀ n, Network (Fin n × B) → Prop

def Target (B : Type) [Fintype B] (F : Type*) [Field F] (m : Measure)
    (adm : Class B) (cmp : Comparison) (ε : ℝ) : Problem (Symbol (Port B)) := fun w ans =>
  ∃ (n : ℕ) (p : Parameter) (K : Network (Fin n × B)), 0 < n ∧
    w = encode p (block K) ∧ K.Simple ∧ adm n K ∧
    Robust cmp n p ε (m.price K F (enumeration _)) ans

theorem target_disjoint [Fintype B] (F : Type*) [Field F] (m : Measure)
    (adm : Class B) (cmp : Comparison) {ε : ℝ} (pos : 0 < ε) :
    DisjointAnswers (Target B F m adm cmp ε) := by
  rintro w b c ⟨n,p,G,_,e,_,_,h⟩ ⟨k,q,H,_,f,_,_,u⟩
  obtain ⟨rfl,rfl⟩ := matching (e.symm.trans f)
  have eq := block_inj _ _ (matching_data (e.symm.trans f))
  subst H
  exact robust_unique pos h u

end TensorFrontier.Cubic.Hardness
