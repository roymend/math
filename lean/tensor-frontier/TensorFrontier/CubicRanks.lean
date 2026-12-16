import TensorFrontier.SupportCosts

/-!
# All four rank exponents agree for the cubic construction
-/
noncomputable section
open Finset
open scoped BigOperators Classical
namespace TensorFrontier.Cubic

variable {V W : Type} {d : V → V → ℝ} {u v x y z P Q : V}

namespace Network
variable (G : Network V)

variable [Fintype V] {n : ℕ}

open Relax

variable [Nonempty V] (F : Type*) [Field F] (e : Fin n ≃ V × Node)

theorem rate_eq {R : ℕ → ℕ → Prop} (h : Within (G.inflate.tensor F e) R) :
    rate R = 30 * Fintype.card V + G.maxCut := by
  have : Nonempty Node := ⟨.terminal 0⟩
  have := has_vertices e
  obtain ⟨lo,hi⟩ := rate_bounds h G.result (by
    rintro s r hs _ ⟨T,same,b⟩
    exact G.lower.trans (G.inflate.cut_bound (F := F) G.simple e same b hs))
  exact le_antisymm (hi.trans (G.exponent_le F e)) lo

/-- All prices are base-two, for one binary wire per edge. -/
theorem rank_exponents :
    G.inflate.exponent F e = G.result ∧
    rate (supportRank (G.inflate.tensor F e)) = G.result ∧
    rate (borderRank (G.inflate.tensor F e)) = G.result ∧
    rate (borderSupportRank (G.inflate.tensor F e)) = G.result :=
  ⟨G.rank_eq F e,G.rate_eq F e (support_within _),
    G.rate_eq F e (border_within _),G.rate_eq F e (both_within _)⟩

omit [Nonempty V] in
theorem dimension (i : Fin n) : Fintype.card (Leg (G.inflate.edge e) 2 i) = 8 := by
  have size : Fintype.card {j // G.inflate.edge e i j} = 3 := by
    let f : {j // G.inflate.edge e i j} ≃ {u // G.inflate.Adj (e i) u} :=
      e.subtypeEquiv (by intro j;rfl)
    exact (Fintype.card_congr f).trans (G.inflate.three G.simple _)
  unfold Leg
  rw [Fintype.card_fun,Fintype.card_fin,size]
  decide

end Network

end TensorFrontier.Cubic
