import SingleSolve.Recursion
namespace SingleSolve
noncomputable section
open Matrix
variable {R : Type} [CommRing R] {n : ℕ} {S : Set R} {C t : ℝ} {ρ : R →+* ℤ}
set_option maxHeartbeats 1200000

lemma padded_size (hn : 0 < n) : ∃ k j : ℕ, 2^k = n+j ∧ n+j ≤ 2*n := by
  have h : ∃ k : ℕ, n ≤ 2^k := ⟨n,Nat.lt_two_pow_self.le⟩
  have e := Nat.find_spec h
  refine ⟨Nat.find h,2^Nat.find h - n,by omega,?_⟩
  cases he : Nat.find h with
  | zero => simp; omega
  | succ k =>
    have hh := Nat.find_min h (show k < Nat.find h by omega)
    rw [pow_succ]; omega

lemma pad_solve (good : Good ρ) (hc : 0 < C) (ht : 2 ≤ t) (fast : Fast C t)
    (hn : 0 < n) (hs : Consts S)
    {A B : Mat R (Fin n)} (ha : Ready S A) (hb : Ready S B) (a : ρ.mapMatrix A = 1) :
    ∃ T X, Cost S ((7*C+4)*2^t*(n:ℝ)^t) T ∧ Ready T X ∧ A*X = B := by
  obtain ⟨k,j,hk,hj⟩ := padded_size hn
  have ih : InvertibleCost R ρ (2^k) ((6*C+4)*(↑(2^k : ℕ):ℝ)^t) := inv_pow good hc ht fast k
  rw [hk] at ih
  let e : Fin (n+j) ≃ (Fin n ⊕ Fin j) := finSumFinEquiv.symm
  let A' : Mat R (Fin n ⊕ Fin j) := fromBlocks A 0 0 1
  let B' : Mat R (Fin n ⊕ Fin j) := fromBlocks B 0 0 0
  have aa : Ready S A' := by
    rintro (u|u) (v|v)
    · exact ha u v
    · exact hs.zero
    · exact hs.zero
    · change (1 : Mat R (Fin j)) u v ∈ S
      rw [one_apply]; split
      · exact hs.one
      · exact hs.zero
  have bb : Ready S B' := by
    rintro (u|u) (v|v)
    · exact hb u v
    all_goals exact hs.zero
  have ae : ρ.mapMatrix A' = 1 := by
    have h (u v) : ρ (A u v) = (1 : Mat ℤ (Fin n)) u v :=
      congrArg (fun X : Mat ℤ (Fin n) => X u v) a
    apply Matrix.ext
    rintro (u|u) (v|v) <;> simp [A',RingHom.mapMatrix_apply,h,one_apply,apply_ite ρ]
  have aee : ρ.mapMatrix (A'.submatrix e e) = 1 := by
    change (ρ.mapMatrix A').submatrix e e = _
    rw [ae,submatrix_one_equiv]
  obtain ⟨_,X,p,hx,eq⟩ := ih (A := A'.submatrix e e) hs (fun _ _ => aa _ _) aee
  obtain ⟨T,q,hy⟩ := mm fast (n := n+j) (B := B'.submatrix e e) (by omega) (hs.move p)
    hx (fun _ _ => (bb.move p) _ _)
  let Y := (X * B'.submatrix e e).submatrix e.symm e.symm
  have ey : A' * Y = B' := by
    have e₁ := unperm e A' X eq
    have e₂ : Y = X.submatrix e.symm e.symm * B' := by
      unfold Y
      rw [← submatrix_mul_equiv _ _ _ e.symm]
      simp [submatrix_submatrix]
    rw [e₂,← mul_assoc,e₁,one_mul]
  have answer : A * Y.toBlocks₁₁ = B := by
    unfold A' B' at ey
    rw [← fromBlocks_toBlocks Y,fromBlocks_multiply,fromBlocks_inj] at ey
    simpa using ey.1
  refine ⟨T,Y.toBlocks₁₁,(p.join q).weaken ?_,fun _ _ => hy _ _,answer⟩
  have bound := Real.rpow_le_rpow (show (0:ℝ) ≤ ↑(n+j) by positivity)
    (show (↑(n+j):ℝ) ≤ 2*(n:ℝ) by exact_mod_cast hj) (by linarith : 0 ≤ t)
  rw [Real.mul_rpow (by norm_num) (by positivity)] at bound
  have hh := mul_le_mul_of_nonneg_left bound (show 0 ≤ 7*C+4 by positivity)
  linarith
end
end SingleSolve
