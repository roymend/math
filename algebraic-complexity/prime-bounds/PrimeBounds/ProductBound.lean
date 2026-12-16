import PrimeBounds.LiftProgram
import PrimeBounds.TraceBound

/-! # Passing from the product to the trace and removing lower-order terms -/
noncomputable section
open scoped Classical BigOperators
open MvPolynomial
namespace PrimeBounds
namespace Circuit
variable {K I F : Type} [Field K] [Field F]

open Twist
namespace Squared
variable {A M : Type} [Fintype A] [Fintype M]


abbrev Inputs (M : Type) := Fin 2 × (M × M)

/-- Entry i,k of the product of an entrywise square and a second matrix. -/
def product (K : Type) [Field K] (i k : M) : RF K (Inputs M) :=
  ∑ j : M, input K ((0,i,j) : Inputs M)^2 * input K (1,j,k)

def enlarge (M : Type) : Inputs M ↪ Letters M where
  toFun a := (a.1.castSucc,a.2)
  inj' := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    simp at h
    exact Prod.ext h.1 h.2

theorem to_trace {s : ℕ} {T : Set (RF K (Inputs M))}
    (h : Run (constants K (Inputs M)) (initial (constants K (Inputs M))) s T)
    (he : ∀ i k, product K i k ∈ T) :
    ∃ U, Run (constants K (Letters M)) (initial (constants K (Letters M)))
      (s+(Fintype.card M)^2) U ∧ trace K M ∈ U := by
  obtain ⟨V,hV,hp⟩ := h.extendVars (enlarge M)
  let x (a : M × M) := extendVars K (enlarge M) (product K a.1 a.2)
  let y (a : M × M) := input K ((2,a.2,a.1) : Letters M)
  have hz : 0 ∈ initial (constants K (Letters M)) := .inl ⟨0,map_zero _⟩
  have ho : 1 ∈ constants K (Letters M) := ⟨1,map_one _⟩
  obtain ⟨U,r,_,hw⟩ := hV.dot hz ho x y (fun a => hp _ (he _ _))
    (fun a => hV.subset (.inr ⟨(2,a.2,a.1),rfl⟩)) Finset.univ
  rw [Finset.card_univ,Fintype.card_prod,← sq] at r
  have e : trace K M = ∑ a, x a * y a := by
    rw [trace,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    simp only [x,y,product,map_sum,map_mul,map_pow,extendVars_input,Finset.sum_mul]
    rfl
  exact ⟨U,r,e.symm ▸ hw⟩

theorem product_bound [CharP K 2] [Nonempty M] (fl : Flats (RF K (Letters M)))
    {s : ℕ} {T : Set (RF K (Inputs M))}
    (h : Run (constants K (Inputs M)) (initial (constants K (Inputs M))) s T)
    (he : ∀ i k, product K i k ∈ T) :
    (Fintype.card M : ℝ)^exponent ≤ 1610612736 * (s+(Fintype.card M : ℝ)^2+1) := by
  obtain ⟨U,r,hu⟩ := to_trace h he
  simpa using trace_bound fl r hu

theorem large_sizes :
    ∀ᶠ m : ℕ in Filter.atTop, ∀ s : ℕ,
      (m:ℝ)^exponent ≤ 1610612736 * (s+(m:ℝ)^2+1) →
      (m:ℝ)^exponent ≤ 3221225472 * s := by
  have hr := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/90000)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hr.eventually (Filter.eventually_ge_atTop (6442450944:ℝ)),
    Filter.eventually_ge_atTop 1] with m hm h1 s hs
  change 6442450944 ≤ (m:ℝ)^(1/90000:ℝ) at hm
  have h2 : 1 ≤ (m:ℝ)^2 := one_le_pow₀ (by exact_mod_cast h1)
  have ht : 6442450944 * (m:ℝ)^2 ≤ (m:ℝ)^exponent := by
    rw [exponent, Real.rpow_add (by exact_mod_cast (show 0 < m by omega) : (0:ℝ) < m),
      Real.rpow_two,mul_comm]
    exact mul_le_mul_of_nonneg_left hm (sq_nonneg _)
  linarith

end Squared
end Circuit
end PrimeBounds
