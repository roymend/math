import SingleSolve.Affine

namespace SingleSolve
open OAI.LinearAlgebra.SpectralBooks OAI.MatrixMultiplication.Foundation
open Polynomial Matrix
noncomputable section
variable {F K : Type} [Field F] [Field K] {n m s : ℕ}
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 4096

lemma dg_map (h : Fin n → ℕ) (t : F) :
    (inc F).mapMatrix (dg h t) = dg h (inc F t) := by
  apply Matrix.ext
  intro i j
  by_cases e : i = j <;> simp [dg,RingHom.mapMatrix_apply,e]

lemma spec_inc (M N : Mat F (Fin n)) (b : Fin n → F) (c : Co F (Fin n)) :
    spec (inc F) ((inc F).mapMatrix M) ((inc F).mapMatrix N) (fun i => inc F (b i)) c =
      inc F (spec (RingHom.id F) M N b c) := by
  change _ = ((inc F).comp (spec (RingHom.id F) M N b)) c
  refine DFunLike.congr_fun ?_ c
  apply MvPolynomial.ringHom_ext
  · simp [spec]
  · rintro (⟨_,_⟩|⟨_,_⟩|_) <;> simp [spec,RingHom.mapMatrix_apply,MvPolynomial.eval₂Hom_X']

lemma fiber [CharZero F] (q : P F (Fin n)) (M N : Mat F (Fin n)) (b : Fin n → F)
    (d : Blocks m n) (h : Fin n → ℕ) (a : Fin n →₀ ℕ)
    (hm : StrictMono h) (ha : a ∈ (orbit F (Fin n) q).support)
    (hmin : ∀ e ∈ (orbit F (Fin n) q).support, e ≠ a → wt h a < wt h e)
    (hn : ∀ j, a j ≠ 0) (x y z : Idx m) :
    ∃ p : Polynomial F,
      eval 0 p = spec (RingHom.id F) M N b ((orbit F (Fin n) q).coeff a) *
        matrixTensor F m m m x y z ∧
      ∀ t : F, t^(2*wt h a) * eval t p =
        top (subY (M * dg h t) (dg h t * N) b d a q) x y z := by
  obtain ⟨L,U,hl,hu,he⟩ := test_ldu d x y z (epsA F) (epsB F) (epsC (res d a z F))
  obtain ⟨p,hp,et⟩ := flag (inc F) ((inc F).mapMatrix M) ((inc F).mapMatrix N)
    (fun i => inc F (b i)) q h a hm ha hmin L U hl hu
    (g := piv (d.c z.1) (d.c y.2) (path x y z (epsA F) (epsB F) (epsC (res d a z F))))
  refine ⟨pp p,?_,?_⟩
  · rw [eval_pp,map_zero,hp,spec_inc,proj_left,recover d a hn]
  intro t
  rw [eval_pp,← proj_left,map_pow,et,he]
  change _ = proj F (put (inc F) ((inc F).mapMatrix (M * dg h t) * Y d a F x y z *
    (inc F).mapMatrix (dg h t * N)) (fun i => inc F (b i)) q)
  rw [map_mul,map_mul,dg_map,← mul_assoc]
  rfl

lemma denom_border [CharZero F] (hs : 3*m ≤ n)
    (i : Fin n) (p q : P F (Fin n)) (hne : q ≠ 0)
    (he : p * (gen F (Fin n)).det = num (gen F (Fin n)) (rhs F (Fin n)) i * q)
    {B : Set (P F (Fin n))} (run : Free (inputs F (Fin n)) (3*s) B) (hq : q ∈ B) :
    GeometricBorderRankAtMost (matrixTensor F m m m) (18*s) := by
  let Q := orbit F (Fin n) q
  have hQ : Q.support.Nonempty := MvPolynomial.support_nonempty.mpr (orbit_ne hne)
  obtain ⟨h,a,hmono,ha,hmin⟩ := choose_weight Q.support hQ
  obtain ⟨M,N,b,hc⟩ := spec_ne (Q.coeff a) (MvPolynomial.mem_support_iff.mp ha)
  let c := spec (RingHom.id F) M N b (Q.coeff a)
  have hn := pole i p q he a ha
  choose T hz ht using fiber q M N b (blocks hs) h a hmono ha hmin hn
  apply extraction run hq (fun x y z => C c⁻¹ * T x y z)
  · funext x y z
    change eval 0 (C c⁻¹ * T x y z) = _
    rw [eval_mul,eval_C,hz]
    exact inv_mul_cancel_left₀ hc _
  intro t tne
  refine ⟨_,c⁻¹ * (t^(2*wt h a))⁻¹,subY_aff (M*dg h t) (dg h t*N) b (blocks hs) a,?_⟩
  funext x y z
  change eval t (C c⁻¹ * T x y z) = _
  rw [eval_mul,eval_C,← ht,mul_assoc,inv_mul_cancel_left₀ (pow_ne_zero _ tne)]

/-- The coordinate specification in a field containing the independent inputs.
Multiplying by the generic determinant clears the canonical denominator. -/
def Correct (f : P F (Fin n) →+* K) (i : Fin n) (v : K) : Prop :=
  v * f (gen F (Fin n)).det = f (num (gen F (Fin n)) (rhs F (Fin n)) i)

/-- The quantitative reduction itself, independent of the numerical value of ω. -/
theorem solve_border [CharZero F] (hs : 3*m ≤ n)
    (f : P F (Fin n) →+* K) (inj : Function.Injective f)
    {T : Set K} (run : Run (f '' inputs F (Fin n)) s T)
    (i : Fin n) (v : K) (hv : v ∈ T) (ok : Correct f i v) :
    GeometricBorderRankAtMost (matrixTensor F m m m) (18*s) := by
  obtain ⟨B,r,h⟩ := clear_run f (S := inputs F (Fin n))
    (Or.inl ⟨1,map_one _⟩) run
  obtain ⟨p,_,q,hq,hn,ep⟩ := h v hv
  have ne : q ≠ 0 := fun e => hn (e ▸ map_zero f)
  have e : p * (gen F (Fin n)).det = num (gen F (Fin n)) (rhs F (Fin n)) i * q := by
    apply inj
    unfold Correct at ok
    rw [map_mul,map_mul,ep,← ok,mul_right_comm]
  exact denom_border hs i p q ne e r hq

theorem solve_lower [CharZero F] (hsize : 6 ≤ n)
    (f : P F (Fin n) →+* K) (inj : Function.Injective f)
    {T : Set K} (run : Run (f '' inputs F (Fin n)) s T)
    (i : Fin n) (v : K) (hv : v ∈ T) (ok : Correct f i v) :
    ((n/3 : ℕ) : ℝ) ^ ((9 : ℝ) / 4) / 18 ≤ (s : ℝ) := by
  have hlow := border_bound (n/3) (by omega) _ (square_exponent F)
    (solve_border (by omega) f inj run i v hv ok)
  push_cast at hlow
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<18),mul_comm]
  exact hlow
end
end SingleSolve
