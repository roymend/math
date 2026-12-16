import PrimeBounds.Expenses
/-!
# Quantitative price bound for the alternating word
-/
noncomputable section
open OAI.MatrixMultiplication OAI.LinearAlgebra.SpectralBooks
open OAI.HyperbolicObstruction
open scoped Classical BigOperators Topology RealInnerProductSpace
namespace PrimeBounds
open SiteTensor
namespace Path
open Circuit.Solve
variable {k q : ℕ}
variable {K X Y : Type} [Field K] [MetricSpace X] [MetricSpace Y]
variable {P : SpectralPlacementPrices K X} {Q : SpectralPlacementPrices K Y}
variable {L J H : Type} {d : ℕ} [Fintype J] [Fintype L] [Fintype H]

variable [Nonempty L]

omit [Fintype L] in
theorem labels_exist
    (h : Expansion (H:=H) (menu k) (word (order k) K (L:=L))) : Nonempty H := by
  by_contra he
  have : IsEmpty H := not_nonempty_iff.mp he
  obtain ⟨U,V,W,_,hm⟩ := h
  let l := Classical.arbitrary L
  have eq := congrFun hm (fun _ => l)
  simp [word,trail] at eq

theorem alternating_bound (fl : Flats K) (hk : 0 < k)
    {n : ℕ} (hn : 0 < n) (hw : 2*width k ≤ (2:ℝ)^n)
    {R : ℝ} (hR : fee H ≤ R) (hR' : 2*fee L ≤ R)
    (h : Expansion (H:=H) (menu k) (word (order k) K (L:=L))) :
    gain k * fee L ≤ 3*(R-2*fee L) + (3 * Real.sqrt (2*n) + 1)*(4*n) := by
  obtain ⟨X,met,P,hX,⟨a⟩⟩ := layout fl k (2*n)
  have : Nonempty X := ⟨a.center⟩
  have : Nonempty H := labels_exist h
  have : Nonempty (↥(menu k)) := (menu_nonempty k hk).to_subtype
  obtain ⟨U,V,W,hl,eq⟩ := h
  let terms (c : ↥(menu k)) := ∑ l, W c.val l * U c.val l * V c.val l
  have he : word (order k) K = ∑ c, terms c := by
    rw [eq]
    exact (Finset.sum_attach (menu k) _).symm
  obtain ⟨c,hs⟩ := Cost.summand P a.site (D:=fun _ => L) terms
  change quoteAt P a.site (∑ i, terms i) ≤ quoteAt P a.site (terms c) +
    P.diagonal (Finset.univ.image a.site) * fee (↥(menu k)) at hs
  rw [← he,target] at hs
  have hc := menu_legal c.property
  have hb : quoteAt P a.site (terms c) ≤ _ :=
    cut_cost P a hc.divides (margins P a hc) (hl _ c.property) hR hR'
  have ho := mul_le_mul (tip_cost P a hX hn hw) (menu_log k hk hw)
    (fee_nonneg _) (by positivity)
  linarith

end Path
end PrimeBounds
