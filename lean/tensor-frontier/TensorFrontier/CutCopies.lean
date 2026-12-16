import TensorFrontier.SubcubicHardness

/-!
# Amplification by disjoint copies

We take copies of the cubic graph before applying either replacement.
Additivity of maximum cut follows by restriction to components.
This route needs no general assertion about multiplicativity of
asymptotic rank under changes in the number of vertices.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic

namespace Network
variable {V : Type} (H : Network V) (r : ℕ)

def copies : Network (Fin r × V) where
  mate z :=
    let p := H.mate (z.1.2,z.2)
    ((z.1.1,p.1),p.2)
  back := by
    rintro ⟨⟨i,v⟩,j⟩
    simp only [Prod.mk.eta,H.back (v,j)]
  other := by
    rintro ⟨⟨i,v⟩,j⟩ e
    exact H.other (v,j) (congrArg Prod.snd e)

variable [Fintype V]

theorem copies_value (a : Fin r × V → Bool) :
    (H.copies r).value a = ∑ i, H.value (fun v => a (i,v)) := by
  simp only [value,score,Fintype.sum_prod_type,← Finset.sum_div]
  rfl

theorem copies_cut : (H.copies r).maxCut = r * H.maxCut := by
  apply le_antisymm
  · rw [maxCut,H.copies_value]
    have h := Finset.sum_le_sum (s := univ) (fun (i : Fin r) _ =>
      H.cut_le (fun v => (H.copies r).best (i,v)))
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using h
  · have e := (H.copies r).cut_le (fun z => H.best z.2)
    rw [H.copies_value] at e
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at e
    exact e

end Network

namespace Hardness.Additive
open Paired
variable {n r : ℕ} {c a ε : ℝ} {s t : ℝ} {u v : ℚ} {b : Bool}

theorem copies_amount (G : Subcubic (Fin n)) :
    c * Fintype.card (Fin r × Fin n × Bool) + (G.double.copies r).maxCut =
      r * amount G c := by
  rw [Fintype.card_prod,Fintype.card_fin,Network.copies_cut]
  unfold amount
  push_cast
  ring

theorem room (G : Subcubic (Fin n)) (uv : u < v) (hc : 0 ≤ c) :
    ((v:ℝ)-u)/6*n ≤ Paired.error u v c * amount G c := by
  have low := G.double.dense
  have large : (2*c+2)*n ≤ amount G c := by
    unfold amount
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at low ⊢
    push_cast at low ⊢
    linarith only [low]
  have p : 0 < (v:ℝ)-u := sub_pos.mpr (by exact_mod_cast uv)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left large (error_pos uv hc).le)
  rw [Paired.error]
  have : 0 < 2*c+3 := by positivity
  field_simp
  nlinarith only [mul_nonneg hc (Nat.cast_nonneg (α:=ℝ) n)]

theorem scale_exists (ε : ℝ) (uv : u < v) :
    ∃ r : ℕ, 0 < r ∧ ε ≤ r * (((v:ℝ)-u)/6) := by
  have hp : 0 < ((v:ℝ)-u)/6 := by
    have : (u:ℝ) < v := by exact_mod_cast uv
    linarith
  obtain ⟨r,hr⟩ := exists_nat_gt (ε / (((v:ℝ)-u)/6))
  exact ⟨r+1,Nat.succ_pos _,(div_le_iff₀ hp).mp (by push_cast;linarith)⟩

theorem amplify (G : Subcubic (Fin n)) (hn : 0 < n)
    (su : s < u) (uv : u < v) (vt : (v:ℝ) < t) (hc : 0 ≤ c) (gap : Gap s t G b)
    (hr : 0 < r) (scale : ε ≤ r * (((v:ℝ)-u)/6))
    (ha : |a - r * amount G c| ≤ ε*n) :
    threshold u v c n G.total (a/r) ↔ b = true := by
  have pr : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  apply Paired.separate G hn su uv vt hc gap
  rw [div_sub' pr.ne',abs_div,abs_of_pos pr,div_le_iff₀ pr]
  refine ha.trans ((mul_le_mul_of_nonneg_right scale (Nat.cast_nonneg n)).trans ?_)
  rw [mul_assoc,mul_comm _ (r:ℝ)]
  exact mul_le_mul_of_nonneg_left (room G uv hc) pr.le

end Hardness.Additive
end TensorFrontier.Cubic
