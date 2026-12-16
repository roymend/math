import SingleSolve.Schur

namespace SingleSolve
noncomputable section
open Matrix
variable {R : Type} [CommRing R] {n : ℕ} {S : Set R} {C t : ℝ} {ρ : R →+* ℤ}
set_option maxHeartbeats 1100000

lemma unperm {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (e : J ≃ I) (A : Mat R I) (B : Mat R J) (h : A.submatrix e e * B = 1) :
    A * B.submatrix e.symm e.symm = 1 := by
  have eq := congrArg (fun W : Mat R J => W.submatrix e.symm e.symm) h
  have r := submatrix_mul_equiv (A.submatrix e e) B e.symm e.symm e.symm
  change ((A.submatrix e e) * B).submatrix e.symm e.symm = (1 : Mat R J).submatrix e.symm e.symm at eq
  rw [← r] at eq
  simpa [submatrix_submatrix,submatrix_one_equiv] using eq

lemma rec_cost (hc : 0 < C) (ht : 2 ≤ t) (hn : 0 < n) :
    2*((6*C+4)*(n:ℝ)^t)+6*(C*(n:ℝ)^t)+4*(n:ℝ)^2 ≤
      (6*C+4)*((↑(n+n):ℝ)^t) := by
  have ha : (n:ℝ)^2 ≤ (n:ℝ)^t := by
    simpa using Real.rpow_le_rpow_of_exponent_le (x := (n:ℝ)) (by exact_mod_cast hn) ht
  have hb : (4:ℝ) ≤ (2:ℝ)^t := by
    convert Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num) ht using 1
    norm_num
  rw [Nat.cast_add,← two_mul,Real.mul_rpow (by norm_num) (by positivity)]
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb
    (show 0 ≤ (n:ℝ)^t by positivity)) (show 0 ≤ 6*C+4 by positivity)
  nlinarith [show 0 ≤ C*(n:ℝ)^t by positivity]

lemma inv_step (hc : 0 < C) (ht : 2 ≤ t) (fast : Fast C t) (hn : 0 < n)
    (ih : InvertibleCost R ρ n ((6*C+4)*(n:ℝ)^t)) :
    InvertibleCost R ρ (n+n) ((6*C+4)*(↑(n+n):ℝ)^t) := by
  intro S A hs hA a
  let e : Fin n ⊕ Fin n ≃ Fin (n+n) := finSumFinEquiv
  let B := A.submatrix e e
  have b : ρ.mapMatrix B = 1 := by
    change (ρ.mapMatrix A).submatrix e e = _
    rw [a,submatrix_one_equiv]
  have bb : ρ.mapMatrix B.toBlocks₁₁ = 1 := by
    change (ρ.mapMatrix B).submatrix Sum.inl Sum.inl = _
    rw [b,submatrix_one _ Sum.inl_injective]
  have be : ρ.mapMatrix B.toBlocks₂₂ = 1 := by
    change (ρ.mapMatrix B).submatrix Sum.inr Sum.inr = _
    rw [b,submatrix_one _ Sum.inr_injective]
  have bc : ρ.mapMatrix B.toBlocks₁₂ = 0 := by
    apply Matrix.ext; intro i j
    change (ρ.mapMatrix B) (.inl i) (.inr j) = 0
    simp [b,one_apply]
  obtain ⟨T,X,p,hx,h⟩ := step ih fast hn hs (A := B.toBlocks₁₁) (B := B.toBlocks₁₂) (E := B.toBlocks₂₂) (D := B.toBlocks₂₁)
    (fun i j => hA _ _) (fun i j => hA _ _) (fun i j => hA _ _) (fun i j => hA _ _) bb bc be
  rw [fromBlocks_toBlocks] at h
  exact ⟨T,_,p.weaken (rec_cost hc ht hn),fun i j => hx _ _,unperm e A X h⟩

lemma inv_pow (good : Good ρ) (hc : 0 < C) (ht : 2 ≤ t) (fast : Fast C t) (k : ℕ) :
    InvertibleCost R ρ (2^k) ((6*C+4)*(↑(2^k : ℕ):ℝ)^t) := by
  induction k with
  | zero =>
    rw [pow_zero]
    intro S A hs hA a
    have e : ρ (A 0 0) = 1 := by
      change (ρ.mapMatrix A) 0 0 = 1
      simp [a]
    obtain ⟨u,hu⟩ := (good _ e).exists_right_inv
    refine ⟨_,of (fun _ _ => u),⟨_,Plan.nil.inv (hA 0 0) hu,?_⟩,fun _ _ => .inl rfl,?_⟩
    · simp; linarith
    · ext i j
      fin_cases i; fin_cases j
      simpa [Matrix.mul_apply] using hu
  | succ k ihk =>
    rw [pow_succ,mul_two]
    exact inv_step hc ht fast (by positivity) ihk
end
end SingleSolve
