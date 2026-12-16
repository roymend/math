import TensorFrontier.EdgeSum
import TensorFrontier.PriceSpace
import TensorFrontier.ActualMass

/-!
# Odd-cycle complements, metric relaxation and exact rank

For each field the normalized maximizing point supplies a CAT(0)
configuration of content at most one. Thus the spectral comparison for
this graph is a theorem. Combining both bounds also determines κ.
-/
noncomputable section
open Finset
open scoped Classical
namespace TensorFrontier.OddGraph
open TensorFrontier.Polygon GraphPrice
variable {F : Type*} [Field F] {m d : ℕ} {X : Type*} [MetricSpace X]

open OAI.LinearAlgebra.SpectralBooks SiteTensor

theorem mass_bound (φ : Point F (Vertex m)) (x : Vertex m → X)
    (hdist : ∀ i j, dist (x i) (x j) = rawWireDistance φ 1 i j) :
    MassBound (sequence x) (2*m+1) 1 := by
  intro w hw _
  unfold quad mass
  simp only [← Fin.sum_univ_eq_sum_range,at_fin,hdist,one_mul,Finset.mul_sum,← mul_assoc]
  simpa only [Finset.mul_sum,← mul_assoc] using actual_mass φ (fun i => w i.val) (fun _ => hw _)

theorem realization (F : Type*) [Field F] (hd : 2 ≤ d) (hm : 2 ≤ m) :
    ∃ (X : Type) (_ : MetricSpace X) (P : Seq X), CAT0 X ∧ Period P (2*m+1) ∧
      MassBound P (2*m+1) 1 ∧ tau F m d = edges P (2*m+1) := by
  let _ : Nontrivial (Vertex m) := ⟨⟨0,⟨1,by omega⟩,by simp⟩⟩
  obtain ⟨φ,hφ⟩ := graph_max F (@Adj m) sym (by simp [Adj]) hd
  obtain ⟨Y,mY,Q,x,hY,hx,_⟩ := placement φ
  let := mY
  refine ⟨Y,mY,sequence x,arc_length hY,periodic x,mass_bound φ x hx,?_⟩
  simp only [edge_sum x hm,hx]
  exact hφ

theorem spectral_upper (hd : 2 ≤ d) (hm : 2 ≤ m) : tau F m d ≤ kappa m := by
  obtain ⟨X,mX,P,hX,h,hmass,hτ⟩ := realization F hd hm
  let := mX
  rw [hτ]
  have hb : BddAbove (kappaValues m) := ⟨target m,kappa_bound hm⟩
  rcases le_or_gt (edges P (2*m+1)) 0 with he|he
  · exact he.trans (le_csSup hb (Set.mem_insert _ _))
  have hc : 0 < content P (2*m+1) := by
    have hle := conjecture_10_3_metric hX h hm
    by_contra! hn
    exact he.not_ge (hle.trans (mul_nonpos_of_nonneg_of_nonpos (target_nonneg (by omega)) hn))
  have hc' : content P (2*m+1) ≤ 1 := by
    have he' : (values P (2*m+1)).Nonempty := by
      by_contra h0
      rw [content,Set.not_nonempty_iff_eq_empty.mp h0,Real.sSup_empty] at hc
      exact lt_irrefl _ hc
    apply csSup_le he'
    rintro _ ⟨w,hw,hp,rfl⟩
    exact (div_le_iff₀ (by positivity)).mpr (hmass w hw hp)
  refine le_trans (le_div_iff₀ hc |>.mpr (mul_le_of_le_one_right he.le hc')) (le_csSup hb ?_)
  exact Set.mem_insert_of_mem _ ⟨X,mX,P,hX,h,hc,rfl⟩

/-- Tomar, Conjecture 10.3. The equality is field-independent. -/
theorem conjecture_10_3_rank (hd : 2 ≤ d) (hm : 2 ≤ m) :
    tau F m d = ((m:ℝ)-1)*(2*m+3)^2/(4*(m+1)) :=
  le_antisymm ((spectral_upper hd hm).trans (kappa_upper hm)) (lower hd hm)

theorem conjecture_10_3_kappa (hm : 2 ≤ m) :
    kappa m = ((m:ℝ)-1)*(2*m+3)^2/(4*(m+1)) :=
  le_antisymm (kappa_upper hm) ((lower (F := ℚ) (d := 2) le_rfl hm).trans (spectral_upper le_rfl hm))

end TensorFrontier.OddGraph
