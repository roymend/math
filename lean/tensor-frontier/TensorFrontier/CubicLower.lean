import TensorFrontier.CubicUpper
import TensorFrontier.CrossingRank

/-!
# A cut bounds all coefficient choices and their algebraic limits
-/
noncomputable section
open Finset
open scoped BigOperators Classical
namespace TensorFrontier.Cubic

variable {V W : Type} {d : V → V → ℝ} {u v x y z P Q : V}

namespace Network
variable (G : Network V)

variable [Fintype V] {n : ℕ}

variable {F K : Type*} [Field F] [Field K] {s r : ℕ}

theorem cut_count (simple : G.Simple) (e : Fin n ≃ V) (c : V → Bool) :
    G.value c = (crossings (G.edge e) (c ∘ e):ℝ) := by
  have h := G.numbered simple e (cut (c ∘ e))
  have eq : (fun u v => cut (c ∘ e) (e.symm u) (e.symm v)) = cut c := by
    funext u v
    simp [cut]
  rw [eq] at h
  exact h.trans (crossing_sum (G.edge_sym e) (c ∘ e))

theorem cut_bound (simple : G.Simple) (e : Fin n ≃ V)
    {T : ArrayTensor K (fun v => Fin s → Leg (G.edge e) 2 v)}
    (same : ∀ x, T x ≠ 0 ↔ ((G.tensor F e).power s) x ≠ 0)
    (b : Border T r) (hs : 1 ≤ s) :
    G.maxCut ≤ Real.logb 2 r / s := by
  let c := G.best ∘ e
  have low := crossing_rank (G.edge_sym e) c same b
  let m := crossings (G.edge e) c
  have high := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (by positivity : (0:ℝ)<(2:ℝ)^(s*m)) (by exact_mod_cast low : (2:ℝ)^(s*m) ≤ r)
  rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one,Nat.cast_mul,mul_comm] at high
  rw [maxCut,G.cut_count simple e,le_div_iff₀ (by exact_mod_cast hs : (0:ℝ)<s)]
  exact high

omit [Fintype V] in
theorem has_vertices [Nonempty V] (e : Fin n ≃ V) : NeZero n := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact ⟨(Fin.pos_iff_nonempty.mpr ⟨e.symm v⟩).ne'⟩

theorem cut_exponent (F : Type*) [Field F] [Nonempty V] (simple : G.Simple) (e : Fin n ≃ V) :
    G.maxCut ≤ G.exponent F e := by
  have := has_vertices e
  apply ArrayTensor.exponent_lower
  exact fun _ _ hs _ rank => G.cut_bound (F := F) simple e (fun _ => Iff.rfl)
    (exact_border rank) hs

theorem rank_eq (F : Type*) [Field F] [Nonempty V] (e : Fin n ≃ V × Node) :
    G.inflate.exponent F e = 30*Fintype.card V + G.maxCut := by
  have : Nonempty Node := ⟨.terminal 0⟩
  exact le_antisymm (G.exponent_le F e) (G.lower.trans (G.inflate.cut_exponent F G.simple e))

end Network

end TensorFrontier.Cubic
