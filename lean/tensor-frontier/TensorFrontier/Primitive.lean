import TensorFrontier.MomentSum

/-! # Remove common factors and preserve nonzero evaluations -/
noncomputable section
open Finset Polynomial
open scoped Classical BigOperators
namespace TensorFrontier.Moments

variable {J I L : Type} [Fintype J] [Field L]
    {s : Finset I} {d : I → J → ℕ} {c : I → L} {a : Orders J}

omit [Fintype J] in
theorem primitive (hs : Distinct s d c) :
    ∃ (m : J → ℕ) (p : I → J → ℕ), Distinct s p c ∧
      (∀ i ∈ s, d i = m + p i) ∧ ∀ j, ∃ i ∈ s, p i j = 0 := by
  choose k hk hmin using fun j => exists_min_image s (fun i => d i j) hs.ne
  let m (j : J) := d (k j) j
  let p (i : I) := d i - m
  have eq (i) (hi : i ∈ s) : d i = m + p i := by
    funext j
    exact (Nat.add_sub_of_le (hmin j i hi)).symm
  refine ⟨m,p,⟨hs.ne,hs.nz,?_⟩,eq,fun j => ⟨k j,hk j,by simp [p,m]⟩⟩
  intro i hi j hj e
  exact hs.inj hi hj (by rw [eq i hi,eq j hj,e])

theorem recover {A : Finset J} {u : J → L} {m : J → ℕ} {p : I → J → ℕ}
    (hn : s.Nonempty) (eq : ∀ i ∈ s, d i = m + p i)
    (ha : ∀ i ∈ s, ∀ j ∈ A, d i j = 0) (hz : ∀ j, u j = 0 ↔ j ∈ A)
    (h : value s p c u ≠ 0) : value s d c u ≠ 0 := by
  have hm : term m u ≠ 0 := by
    obtain ⟨i,hi⟩ := hn
    apply prod_ne_zero_iff.mpr
    intro j _
    by_cases e : j ∈ A
    · have he := ha i hi j e
      rw [eq i hi,Pi.add_apply] at he
      simp [show m j = 0 by omega]
    · exact pow_ne_zero _ (mt (hz j).mp e)
  suffices value s d c u = term m u * value s p c u from this.symm ▸ mul_ne_zero hm h
  rw [value,value,mul_sum]
  exact sum_congr rfl fun i hi => by rw [eq i hi,term_add,mul_left_comm]

omit [Fintype J] in
theorem perturb_nonzero {j : J} {u v : J → L} (hv : v j ≠ 0) :
    line a u v j ≠ 0 := by
  intro h
  have he := congrArg (fun P : Polynomial L => P.coeff (a j)) h
  simp [line, coeff_C_of_ne_zero (a.pos j).ne', coeff_C_mul] at he
  exact hv he

theorem perturb [Infinite L] {A : Finset J} {u v : J → L} {r t : ℕ}
    (hu : Reach a r u) (hv : Reach a t v)
    (zu : ∀ j ∈ A, u j = 0) (zv : ∀ j, v j = 0 ↔ j ∈ A)
    (hn : along a s d c u v ≠ 0) :
    ∃ z : J → L, Reach a (r+t) z ∧ (∀ j, z j = 0 ↔ j ∈ A) ∧ value s d c z ≠ 0 := by
  let B := univ.filter fun j => j ∉ A
  let P := along a s d c u v * ∏ j ∈ B, line a u v j
  have hp : P ≠ 0 := mul_ne_zero hn (prod_ne_zero_iff.mpr fun j hj =>
    perturb_nonzero (mt (zv j).mp (mem_filter.mp hj).2))
  have hit : ∃ x : L, P.eval x ≠ 0 := by
    by_contra! h
    exact hp (Polynomial.funext fun x => by rw [h,eval_zero])
  obtain ⟨x,hx⟩ := hit
  dsimp only [P] at hx
  rw [eval_mul,eval_prod,along_eval] at hx
  refine ⟨_,hu.add (hv.scale x),fun j => ?_,left_ne_zero_of_mul hx⟩
  by_cases hj : j ∈ A
  · simp [zu j hj,(zv j).mpr hj,hj]
  · have nd := prod_ne_zero_iff.mp (right_ne_zero_of_mul hx) j
      (mem_filter.mpr ⟨mem_univ j,hj⟩)
    simp only [line,eval_add,eval_mul,eval_pow,eval_X,eval_C] at nd
    simp only [Pi.add_apply,iff_of_false nd hj]

end TensorFrontier.Moments
