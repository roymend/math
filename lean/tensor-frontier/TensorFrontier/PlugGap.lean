import TensorFrontier.PlugRanks
import TensorFrontier.CubicGap

/-!
# The approximation reduction at every fixed girth

For each g the auxiliary graph is finite and independent of the
input. Its size can be very large. The tolerance is constant only
when the girth requirement is fixed.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic

namespace Girth
variable {g : ℕ} {X V : Type}

open Relax

def tolerance (X : Type) [Fintype X] : ℝ := 1 / (1000 * (overhead X + 1))

def test (X : Type) [Fintype X] (n : ℕ) (a low : ℝ) :=
  1001 * low < 1000 * (a - overhead X * n)

variable {a b low : ℝ} {n : ℕ}

theorem overhead_ge (X : Type) [Fintype X] : 0 ≤ overhead X := by
  unfold overhead Plug.capacity
  positivity

theorem positive (X : Type) [Fintype X] : 0 < tolerance X := by
  have := overhead_ge X
  unfold tolerance
  positivity

variable [Fintype V] (G : Network V)

theorem estimate (X : Type) [Fintype X] (eq : b = result G X)
    (good : |a-b| ≤ tolerance X * b) :
    |a - overhead X * Fintype.card V - G.maxCut| ≤ (1/1000) * G.maxCut := by
  subst b
  rw [sub_sub]
  apply good.trans
  have hi : result G X ≤ (overhead X + 1) * G.maxCut := by
    rw [result,add_mul,one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left G.dense (overhead_ge X)) le_rfl
  refine (mul_le_mul_of_nonneg_left hi (positive X).le).trans_eq ?_
  have pos := overhead_ge X
  have ne : overhead X + 1 ≠ 0 := by linarith
  unfold tolerance
  field_simp

theorem separate (X : Type) [Fintype X] (eq : b = result G X)
    (good : |a-b| ≤ tolerance X * b) (pos : 0 < low) :
    (G.maxCut ≤ low → ¬test X (Fintype.card V) a low) ∧
    (ratio * low ≤ G.maxCut → test X (Fintype.card V) a low) := by
  have both := abs_le.mp (estimate G X eq good)
  unfold test
  constructor
  · intro small
    linarith only [small,both.2]
  intro large
  unfold ratio at large
  linarith only [pos,large,both.1]

def Objective {Y : Type} [Fintype Y] (H : Network Y) (F : Type*) [Field F] (e : Fin n ≃ Y)
    (b : ℝ) :=
  b = H.maxCut ∨ b = H.kappa ∨ b = H.kappaP ∨ b = H.exponent F e ∨
  b = rate (supportRank (H.tensor F e)) ∨
  b = rate (borderRank (H.tensor F e)) ∨
  b = rate (borderSupportRank (H.tensor F e))

variable [Nonempty V]

theorem exact_value [Fintype X] (D : Plug X) (hs : D.Simple)
    (F : Type*) [Field F] (e : Fin n ≃ Vertex V X)
    (hb : Objective (replace G D) F e b) : b = result G X := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := exponents G D F e hs
  rcases hb with h|h|h|h|h|h|h
  · exact h.trans (cut_eq G D)
  · exact h.trans (cat_eq G D)
  · exact h.trans (ptolemy_eq G D)
  · exact h.trans h₁
  · exact h.trans h₂
  · exact h.trans h₃
  · exact h.trans h₄

open Words

omit [Nonempty V] in
/-- Every positive girth parameter gives a simple cubic network. -/
theorem construction (hg : 0 < g) :
    let H := replace G (graph g)
    H.Simple ∧ (∀ z, Fintype.card {w // H.Adj z w} = 3) ∧
    g ≤ (underlying H).egirth ∧
    Fintype.card (Vertex V (State g)) =
      Fintype.card V * (21 + 60 * Fintype.card (State g)) ∧
    (∀ p, H.mate p = reply G (request (graph g) p)) := by
  have hs := simple G (graph g) (Words.simple hg)
  exact ⟨hs,Network.three _ hs,high G (Words.rising hg),card_vertex,one_query G (graph g)⟩

theorem gap (hg : 0 < g) (F : Type*) [Field F] (e : Fin n ≃ Vertex V (State g))
    (hb : Objective (replace G (graph g)) F e b)
    (good : |a-b| ≤ tolerance (State g) * b) (pos : 0 < low) :
    0 < tolerance (State g) ∧
    b = overhead (State g) * Fintype.card V + G.maxCut ∧
    (G.maxCut ≤ low → ¬test (State g) (Fintype.card V) a low) ∧
    (ratio * low ≤ G.maxCut → test (State g) (Fintype.card V) a low) := by
  have eq := exact_value G (graph g) (Words.simple hg) F e hb
  exact ⟨positive _,eq,separate G _ eq good pos⟩

end Girth

end TensorFrontier.Cubic
