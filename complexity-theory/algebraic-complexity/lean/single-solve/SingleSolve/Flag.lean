import SingleSolve.Weights

noncomputable section
namespace SingleSolve
open Polynomial Matrix
set_option maxHeartbeats 900000
variable {F R : Type} [Field F] [CommRing R] {n : ℕ}

def Low (L : Mat R (Fin n)) : Prop := ∀ i j, i ≤ j → L i j = (1 : Mat R (Fin n)) i j
def Up (U : Mat R (Fin n)) : Prop := ∀ i j, j ≤ i → U i j = (1 : Mat R (Fin n)) i j
def dg (h : Fin n → ℕ) (t : R) := diagonal (fun j => t ^ h j)
def dl (h : Fin n → ℕ) (L : Mat R (Fin n)) : Mat (Polynomial R) (Fin n) :=
  of fun i j => C (L i j) * X ^ (h i - h j)
def du (h : Fin n → ℕ) (U : Mat R (Fin n)) : Mat (Polynomial R) (Fin n) :=
  of fun i j => C (U i j) * X ^ (h j - h i)

lemma dl_zero {h : Fin n → ℕ} (hm : StrictMono h) {L : Mat R (Fin n)} (hl : Low L) :
    (evalRingHom 0).mapMatrix (dl h L) = 1 := by
  ext i j
  rcases lt_trichotomy i j with e|e|e
  · simp [RingHom.mapMatrix_apply,dl,hl i j e.le,one_apply,e.ne]
  · subst j; simp [RingHom.mapMatrix_apply,dl,hl i i le_rfl]
  · simp [RingHom.mapMatrix_apply,dl,one_apply,e.ne',zero_pow (Nat.sub_ne_zero_of_lt (hm e))]

lemma du_zero {h : Fin n → ℕ} (hm : StrictMono h) {U : Mat R (Fin n)} (hu : Up U) :
    (evalRingHom 0).mapMatrix (du h U) = 1 := by
  ext i j
  rcases lt_trichotomy j i with e|e|e
  · simp [RingHom.mapMatrix_apply,du,hu i j e.le,one_apply,e.ne']
  · subst j; simp [RingHom.mapMatrix_apply,du,hu i i le_rfl]
  · simp [RingHom.mapMatrix_apply,du,one_apply,e.ne,zero_pow (Nat.sub_ne_zero_of_lt (hm e))]

lemma dl_push {h : Fin n → ℕ} (hm : StrictMono h) {L : Mat R (Fin n)} (hl : Low L) (t : R) :
    (evalRingHom t).mapMatrix (dl h L) * dg h t = dg h t * L := by
  ext i j
  simp only [dg,mul_diagonal,diagonal_mul,RingHom.mapMatrix_apply,map_apply,dl,of_apply,
    coe_evalRingHom,eval_mul,eval_C,eval_pow,eval_X]
  rcases le_or_gt j i with e|e
  · rw [mul_assoc,← pow_add,Nat.sub_add_cancel (hm.monotone e),mul_comm]
  · simp [hl i j e.le,one_apply,e.ne]

lemma du_push {h : Fin n → ℕ} (hm : StrictMono h) {U : Mat R (Fin n)} (hu : Up U) (t : R) :
    dg h t * (evalRingHom t).mapMatrix (du h U) = U * dg h t := by
  ext i j
  simp only [dg,mul_diagonal,diagonal_mul,RingHom.mapMatrix_apply,map_apply,du,of_apply,
    coe_evalRingHom,eval_mul,eval_C,eval_pow,eval_X]
  rcases le_or_gt i j with e|e
  · rw [mul_comm, mul_assoc,← pow_add,Nat.sub_add_cancel (hm.monotone e)]
  · simp [hu i j e.le,one_apply,e.ne']

lemma factor_z (h : Fin n → ℕ) (g : Fin n → R) (t : R) :
    diagonal (fun i => t^(2*h i)*g i) = dg h t * diagonal g * dg h t := by
  unfold dg
  rw [diagonal_mul_diagonal,diagonal_mul_diagonal]
  congr 1
  funext i
  rw [two_mul,pow_add]; ring

lemma spec_eval (f : F →+* R) (M N : Mat (Polynomial R) (Fin n)) (b : Fin n → R)
    (c : Co F (Fin n)) (t : R) :
    eval t (spec (C.comp f) M N (fun i => C (b i)) c) =
    spec f ((evalRingHom t).mapMatrix M) ((evalRingHom t).mapMatrix N) b c := by
  change ((evalRingHom t).comp (spec (C.comp f) M N (fun i => C (b i)))) c = _
  refine DFunLike.congr_fun ?_ c
  apply MvPolynomial.ringHom_ext
  · simp [spec]
  · rintro (⟨_,_⟩|⟨_,_⟩|_) <;> simp [spec,RingHom.mapMatrix_apply,MvPolynomial.eval₂Hom_X']

lemma expand (f : F →+* R) (M N : Mat R (Fin n)) (b g : Fin n → R)
    (h : Fin n → ℕ) (t : R) (q : Di F (Fin n)) :
    subD f M N b (fun i => t^(2*h i)*g i) q =
    ∑ a ∈ q.support, spec f M N b (q.coeff a) * (t^(2*wt h a) * ∏ i, g i ^ a i) := by
  unfold subD
  rw [MvPolynomial.eval₂Hom, RingHom.coe_mk]
  change MvPolynomial.eval₂ _ _ q = _
  rw [MvPolynomial.eval₂_eq]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  rw [Finset.prod_subset (Finset.subset_univ a.support)
    (by intro i _ hi; simp [Finsupp.notMem_support_iff.mp hi])]
  simp_rw [mul_pow,← pow_mul, mul_assoc]
  rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,wt,Finset.mul_sum]
lemma flag (f : F →+* R) (M N : Mat R (Fin n)) (b : Fin n → R)
    (q : P F (Fin n)) (h : Fin n → ℕ) (a : Fin n →₀ ℕ)
    (hm : StrictMono h) (ha : a ∈ (orbit F (Fin n) q).support)
    (hmin : ∀ d ∈ (orbit F (Fin n) q).support, d ≠ a → wt h a < wt h d)
    (L U : Mat R (Fin n)) (g : Fin n → R) (hl : Low L) (hu : Up U) :
    ∃ p : Polynomial R, eval 0 p =
        spec f M N b ((orbit F (Fin n) q).coeff a) * ∏ i, g i ^ a i ∧
      ∀ t : R, t^(2*wt h a) * eval t p =
        put f (M * dg h t * (L * diagonal g * U) * dg h t * N) b q := by
  let Q := orbit F (Fin n) q
  let A := C.mapMatrix M * dl h L
  let B := du h U * C.mapMatrix N
  let c (d : Fin n →₀ ℕ) := spec (C.comp f) A B (fun i => C (b i)) (Q.coeff d)
  have ev (t : R) (d : Fin n →₀ ℕ) : eval t (c d) =
      spec f (M * (evalRingHom t).mapMatrix (dl h L))
        ((evalRingHom t).mapMatrix (du h U) * N) b (Q.coeff d) := by
    have e (V : Mat R (Fin n)) : (evalRingHom t).mapMatrix (C.mapMatrix V) = V := by
      ext; simp [RingHom.mapMatrix_apply]
    unfold c A B
    rw [spec_eval,map_mul,map_mul,e,e]
  refine ⟨∑ d ∈ Q.support, c d * X^(2*wt h d - 2*wt h a) * C (∏ i, g i ^ d i),?_,?_⟩
  · rw [eval_finsetSum,Finset.sum_eq_single_of_mem a ha]
    · simp only [eval_mul,ev,dl_zero hm hl,du_zero hm hu,mul_one,one_mul,Nat.sub_self,
        pow_zero,eval_C]
      rfl
    · intro d hd ne
      have hh := hmin d hd ne
      simp [zero_pow (show 2*wt h d - 2*wt h a ≠ 0 by omega)]
  intro t
  have em : M * dg h t * (L * diagonal g * U) * dg h t * N =
      M * (evalRingHom t).mapMatrix (dl h L) * diagonal (fun i => t^(2*h i)*g i) *
      ((evalRingHom t).mapMatrix (du h U) * N) := by
    rw [factor_z]
    simp only [← mul_assoc]
    rw [mul_assoc M _ (dg h t),dl_push hm hl]
    simp only [mul_assoc]
    rw [← mul_assoc (dg h t) _ N,du_push hm hu,mul_assoc]
  rw [em,← sub_orbit,expand,eval_finsetSum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hh : wt h a ≤ wt h d := by
    by_cases e : d = a
    · exact le_of_eq (by rw [e])
    exact (hmin d hd e).le
  rw [eval_mul,eval_mul,eval_pow,eval_X,eval_C,ev]
  have e : t^(2*wt h a)*t^(2*wt h d-2*wt h a) = t^(2*wt h d) := by
    rw [← pow_add,Nat.add_sub_of_le (by omega)]
  change _ = spec f _ _ b (Q.coeff d) * _
  rw [← e]; ring
end SingleSolve
