import TensorFrontier.PlugCut
import TensorFrontier.PlugGirth
import TensorFrontier.GraphLimits

/-! # Tensor exponents and limits at arbitrary prescribed girth -/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic

namespace Girth
variable {g : ℕ} {X V : Type}

open Relax Filter
open scoped Topology

variable {n : ℕ} [Fintype V] [Nonempty V]

/-- When the cut lower bound and the rank upper bound coincide,
the same squeeze controls every cost between the relaxed and exact ranks. -/
theorem squeeze (H : Network V) (F : Type*) [Field F] (e : Fin n ≃ V)
    (hsimp : H.Simple) {b : ℝ} (lo : b ≤ H.maxCut)
    (val : (H.tensor F e).exponent 2 = b)
    {R : ℕ → ℕ → Prop} (h : Within (H.tensor F e) R) :
    Tendsto (fun s : ℕ => Real.logb 2 (Relax.cost R s) / s) atTop (𝓝 b) := by
  have := Network.has_vertices e
  have nz : ∃ x, H.tensor F e x ≠ 0 := graph_nonzero _ _ _ _
  have hi := (H.tensor F e).tendsto_log_rank nz (show 2 ≤ 2 from le_rfl)
  rw [val] at hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with s hs
    obtain ⟨U,same,b⟩ := h.2 _ _ (h.minimum s).1
    exact lo.trans (H.cut_bound (F := F) hsimp e same b hs)
  · filter_upwards with s
    obtain ⟨U,same,b⟩ := h.2 _ _ (h.minimum s).1
    have low := crossing_rank (H.edge_sym e) (fun _ => false) same b
    have pos : 0 < Relax.cost R s := lt_of_lt_of_le (by positivity) low
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast pos)
      (by exact_mod_cast (h.minimum s).2)

variable [Fintype X] (G : Network V) (D : Plug X)
    (F : Type*) [Field F] (e : Fin n ≃ Vertex V X) (hs : D.Simple)
include hs

theorem rank :
    (replace G D).exponent F e = result G X := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have : Nonempty (Block X) := ⟨.inl (.terminal 0)⟩
  have : Nontrivial (Fin n) :=
    ⟨⟨e.symm (old v (.terminal 0)),e.symm (old v (.terminal 1)),by
      intro eq
      have := e.symm.injective eq
      simp [old] at this⟩⟩
  obtain ⟨d,h,eq⟩ := (replace G D).realization F (simple G D hs) e
  exact le_antisymm (eq.trans_le (upper G D _ h.valid))
    ((lower G D).trans ((replace G D).cut_exponent F (simple G D hs) e))

theorem within {R : ℕ → ℕ → Prop} (h : Within ((replace G D).tensor F e) R) :
    rate R = result G X ∧
    Tendsto (fun s : ℕ => Real.logb 2 (Relax.cost R s) / s) atTop (𝓝 (result G X)) := by
  have : Nonempty (Block X) := ⟨.inl (.terminal 0)⟩
  have := Network.has_vertices e
  obtain ⟨lo,hi⟩ := rate_bounds h (result G X) (by
    rintro s r hs' _ ⟨T,same,b⟩
    exact (lower G D).trans ((replace G D).cut_bound (F := F) (simple G D hs) e same b hs'))
  exact ⟨le_antisymm (hi.trans_eq (rank G D F e hs)) lo,
    squeeze _ _ _ (simple G D hs) (lower G D) (rank G D F e hs) h⟩

theorem exponents :
    let T := (replace G D).tensor F e
    (replace G D).exponent F e = result G X ∧
    rate (supportRank T) = result G X ∧
    rate (borderRank T) = result G X ∧
    rate (borderSupportRank T) = result G X :=
  ⟨rank G D F e hs, (within G D F e hs (support_within _)).1,
    (within G D F e hs (border_within _)).1, (within G D F e hs (both_within _)).1⟩

omit [Nonempty V] in
theorem dimension (i : Fin n) :
    Fintype.card (Leg ((replace G D).edge e) 2 i) = 8 := by
  have size : Fintype.card {j // (replace G D).edge e i j} = 3 := by
    let f : {j // (replace G D).edge e i j} ≃ {u // (replace G D).Adj (e i) u} :=
      e.subtypeEquiv (by intro j;rfl)
    exact (Fintype.card_congr f).trans ((replace G D).three (simple G D hs) _)
  unfold Leg
  rw [Fintype.card_fun,Fintype.card_fin,size]
  decide

end Girth

end TensorFrontier.Cubic
