import TensorFrontier.PowerLimit
import TensorFrontier.OddRank
import TensorFrontier.CubicRanks

/-! # Graph tensor exponents as limits of actual minimum costs -/
noncomputable section
open Finset Filter
open scoped Topology Classical
namespace TensorFrontier
variable {F : Type*} [Field F] {m d : ℕ}

theorem graph_nonzero {V : Type} (E : V → V → Prop) (sym : ∀ i j, E i j → E j i)
    (F : Type*) [Field F] (d : ℕ) [NeZero d] : ∃ x, graphTensor F E sym d x ≠ 0 :=
  ⟨fun _ _ => 0,by simp [graphTensor]⟩

theorem OddGraph.limit (F : Type*) [Field F] [NeZero d] (hd : 2 ≤ d) (hm : 2 ≤ m) :
    Tendsto (fun s : ℕ => Real.logb d ((tensor F m d).power s).cpRank / s)
      atTop (𝓝 (((m:ℝ)-1)*(2*m+3)^2/(4*(m+1)))) := by
  rw [← conjecture_10_3_rank (F := F) hd hm]
  exact (tensor F m d).tendsto_log_rank (graph_nonzero _ _ _ _) hd

namespace Cubic
namespace Relax

def cost (R : ℕ → ℕ → Prop) (s : ℕ) : ℕ := sInf {r | R s r}

variable {V : Type} [Fintype V] [Nonempty V] {Y : V → Type}
  [∀ i, Fintype (Y i)] [∀ i, Nonempty (Y i)]
  {T : ArrayTensor F Y} {R : ℕ → ℕ → Prop}

theorem Within.minimum (h : Within T R) (s : ℕ) :
    R s (cost R s) ∧ cost R s ≤ (T.power s).cpRank := by
  have e : (T.power s).cpRank ∈ {r | R s r} := h.1 _ _ (T.power s).cpRank_spec
  exact ⟨Nat.sInf_mem ⟨_,e⟩,Nat.sInf_le e⟩

end Relax

namespace Network
open Relax
variable {V : Type} [Fintype V] [Nonempty V] {n : ℕ} (G : Network V)
    (F : Type*) [Field F] (e : Fin n ≃ V × Node)

/-- Squeezing works even if the allowed class changes with the power. -/
theorem limit_of_within {R : ℕ → ℕ → Prop} (h : Within (G.inflate.tensor F e) R) :
    Tendsto (fun s : ℕ => Real.logb 2 (cost R s) / s) atTop (𝓝 G.result) := by
  have : Nonempty Node := ⟨.terminal 0⟩
  have := has_vertices e
  have nz : ∃ x, G.inflate.tensor F e x ≠ 0 := graph_nonzero _ _ _ _
  have hi := (G.inflate.tensor F e).tendsto_log_rank nz (show 2 ≤ 2 from le_rfl)
  have val : (G.inflate.tensor F e).exponent 2 = G.result := G.rank_eq F e
  rw [val] at hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with s hs
    obtain ⟨U,same,b⟩ := h.2 _ _ (h.minimum s).1
    exact G.lower.trans (G.inflate.cut_bound (F := F) G.simple e same b hs)
  · filter_upwards with s
    obtain ⟨U,same,b⟩ := h.2 _ _ (h.minimum s).1
    have low := crossing_rank (G.inflate.edge_sym e) (fun _ => false) same b
    have pos : 0 < cost R s := lt_of_lt_of_le (by positivity) low
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast pos)
      (by exact_mod_cast (h.minimum s).2)

theorem limits :
    let T := G.inflate.tensor F e
    ∀ R ∈ ({supportRank T, borderRank T, borderSupportRank T,
      fun s r => (T.power s).RankLE r} : Set (ℕ → ℕ → Prop)),
      Tendsto (fun s : ℕ => Real.logb 2 (cost R s) / s) atTop
        (𝓝 (30 * Fintype.card V + G.maxCut)) := by
  intro T R h
  apply G.limit_of_within F e
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact support_within _
  · exact border_within _
  · exact both_within _
  · exact ⟨fun _ _ b => b, fun _ _ b => ⟨_,same_extend (fun _ => Iff.rfl),extend_rank b⟩⟩

end Network
end Cubic
end TensorFrontier
