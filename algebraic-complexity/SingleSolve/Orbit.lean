import SingleSolve.Border
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.MvPolynomial.Division

noncomputable section
namespace SingleSolve
open MvPolynomial Matrix
set_option maxHeartbeats 800000

abbrev Vars (J : Type) := (J × J) ⊕ J
abbrev Pars (J : Type) := (J × J) ⊕ (J × J) ⊕ J
abbrev P (F J : Type) [CommRing F] := MvPolynomial (Vars J) F
abbrev Co (F J : Type) [CommRing F] := MvPolynomial (Pars J) F
abbrev Di (F J : Type) [CommRing F] := MvPolynomial J (Co F J)
abbrev Mat (R J : Type) := Matrix J J R
variable {F J R : Type} [Field F] [Fintype J] [DecidableEq J] [CommRing R]

def gen (F J : Type) [Field F] : Mat (P F J) J := of fun i j => X (.inl (i,j))
def rhs (F J : Type) [Field F] : J → P F J := fun j => X (.inr j)
def put (f : F →+* R) (M : Mat R J) (b : J → R) : P F J →+* R :=
  eval₂Hom f (Sum.elim (fun ij => M ij.1 ij.2) b)
def spec (f : F →+* R) (M N : Mat R J) (b : J → R) : Co F J →+* R :=
  eval₂Hom f (Sum.elim (fun ij => M ij.1 ij.2) (Sum.elim (fun ij => N ij.1 ij.2) b))
def subD (f : F →+* R) (M N : Mat R J) (b z : J → R) : Di F J →+* R :=
  eval₂Hom (spec f M N b) z
def L0 (F J : Type) [Field F] : Mat (Di F J) J := of fun i j => C (X (.inl (i,j)))
def R0 (F J : Type) [Field F] : Mat (Di F J) J := of fun i j => C (X (.inr (.inl (i,j))))
def orbit (F J : Type) [Field F] [Fintype J] [DecidableEq J] : P F J →+* Di F J :=
  put (C.comp C) (L0 F J * diagonal X * R0 F J) (fun i => C (X (.inr (.inr i))))

lemma put_gen (f : F →+* R) (M : Mat R J) (b : J → R) :
    (put f M b).mapMatrix (gen F J) = M := by
  ext i j
  simp [gen,put,RingHom.mapMatrix_apply]

omit [Fintype J] [DecidableEq J] in
lemma put_rhs (f : F →+* R) (M : Mat R J) (b : J → R) (i : J) :
    put f M b (rhs F J i) = b i := by simp [rhs,put,eval₂Hom_X']

lemma sub_orbit (f : F →+* R) (M N : Mat R J) (b z : J → R) (q : P F J) :
    subD f M N b z (orbit F J q) = put f (M * diagonal z * N) b q := by
  change ((subD f M N b z).comp (orbit F J)) q = _
  refine DFunLike.congr_fun ?_ q
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [subD,orbit,put,spec]
  · rintro (⟨i,j⟩|i)
    · simp [subD,orbit,put,spec,L0,R0,eval₂Hom_X',Matrix.mul_apply,diagonal_apply]
    · simp [subD,orbit,put,spec,eval₂Hom_X']

omit [Fintype J] [DecidableEq J] in
lemma put_self (q : P F J) : put C (gen F J) (rhs F J) q = q := by
  suffices put C (gen F J) (rhs F J) = RingHom.id _ by rw [this]; rfl
  apply MvPolynomial.ringHom_ext
  · intro a; simp [put]
  · rintro (⟨i,j⟩|i) <;> simp [put,gen,rhs]

lemma orbit_ne {q : P F J} (h : q ≠ 0) : orbit F J q ≠ 0 := by
  intro he
  have e := sub_orbit C (gen F J) 1 (rhs F J) (fun _ => 1) q
  rw [he,map_zero,diagonal_one,mul_one,mul_one,put_self] at e
  exact h e.symm

def num (A : Mat R J) (b : J → R) (i : J) : R := ∑ k, A.adjugate i k * b k
lemma put_num (f : F →+* R) (M : Mat R J) (b : J → R) (i : J) :
    put f M b (num (gen F J) (rhs F J) i) = num M b i := by
  have h := (put f M b).map_adjugate (gen F J)
  rw [put_gen] at h
  unfold num
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul, put_rhs]
  exact congrArg (fun A : Mat R J => A i j * b j) h

lemma witness (F : Type) [Field F] (i j : J) :
    ∃ N : Mat F J, num (diagonal (fun k => if k = j then 0 else 1) * N) (fun _ => 1) i ≠ 0 := by
  let N : Mat F J := (1 : Mat F J).submatrix (Equiv.swap i j) id
  have dn : N.det ≠ 0 := by
    by_cases e : i = j
    · subst j; simp [N]
    · simp [N,det_permute,Equiv.Perm.sign_swap e]
  have col (k : J) : N k i = if k = j then 1 else 0 := by
    have h : Equiv.swap i j k = i ↔ k = j := by
      rw [← (Equiv.swap i j).injective.eq_iff (a := k) (b := j),Equiv.swap_apply_right]
    simp [N,one_apply,h]
  have ne : N.adjugate i j ≠ 0 := by
    simpa [mul_apply,col,one_apply] using (show (N.adjugate*N) i i ≠ 0 by
      rw [adjugate_mul]; simpa using dn)
  refine ⟨N,?_⟩
  have eq (k : J) : (∏ l ∈ Finset.univ.erase k, (if l = j then (0 : F) else 1)) =
      if k = j then 1 else 0 := by
    split
    · subst k; exact Finset.prod_eq_one (fun l hl => by simp [(Finset.mem_erase.mp hl).1])
    · rename_i h
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm h,Finset.mem_univ j⟩) (by simp)
  simpa [num,adjugate_mul_distrib,adjugate_diagonal,mul_diagonal,eq] using ne
lemma pole (i : J) (p q : P F J)
    (h : p * (gen F J).det = num (gen F J) (rhs F J) i * q)
    (a : J →₀ ℕ) (ha : a ∈ (orbit F J q).support) (j : J) : a j ≠ 0 := by
  have hd : (X j : Di F J) ∣ orbit F J (gen F J).det := by
    unfold orbit
    rw [RingHom.map_det,put_gen,det_mul,det_mul,det_diagonal]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _) _
  have hn : ¬ (X j : Di F J) ∣ orbit F J (num (gen F J) (rhs F J) i) := by
    rintro ⟨w,hw⟩
    obtain ⟨N,hN⟩ := witness F i j
    have he := sub_orbit (RingHom.id F) 1 N (fun _ => 1)
      (fun k => if k = j then 0 else 1) (num (gen F J) (rhs F J) i)
    rw [hw,map_mul,one_mul,put_num] at he
    apply hN
    rw [← he]
    simp [subD,eval₂Hom_X']
  have e := congrArg (orbit F J) h
  rw [map_mul,map_mul] at e
  have dv := dvd_mul_of_dvd_right hd (orbit F J p)
  rw [e] at dv
  obtain ⟨w,hw⟩ := (X_prime.dvd_or_dvd dv).resolve_left hn
  rw [hw,mem_support_iff,coeff_X_mul'] at ha
  intro hz
  simp [Finsupp.mem_support_iff,hz] at ha

omit [Fintype J] [DecidableEq J] in
lemma spec_ne [Infinite F] (c : Co F J) (hc : c ≠ 0) :
    ∃ (M N : Mat F J) (b : J → F), spec (RingHom.id F) M N b c ≠ 0 := by
  by_contra! h
  apply hc
  apply MvPolynomial.funext
  intro u
  let M : Mat F J := of fun i j => u (.inl (i,j))
  let N : Mat F J := of fun i j => u (.inr (.inl (i,j)))
  let b := fun i => u (.inr (.inr i))
  have e : spec (RingHom.id F) M N b = eval u := by
    apply MvPolynomial.ringHom_ext
    · simp [spec]
    · rintro (⟨_,_⟩|⟨_,_⟩|_) <;> simp [spec,M,N,b,eval₂Hom_X']
  rw [← e,map_zero,h]
end SingleSolve
