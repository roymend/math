import TensorFrontier.Parameterized

/-! # Degree bounds and inclusion via fixed-parameter substitution -/
noncomputable section
open OAI OAI.Hierarchy OAI.Computability.VPVNP
open Finset MvPolynomial
open scoped Classical BigOperators
namespace TensorFrontier.Param
open PolynomiallyBounded
variable {F : Type} [Field F] {σ τ : Type} {n k t d s : ℕ}

theorem Expr.eval_degree {p : MvPolynomial σ F} (e : Expr F σ t d s p)
    (y : σ → MvPolynomial τ F) (hy : ∀ i, (y i).totalDegree ≤ 1) :
    (aeval y p).totalDegree ≤ s := by
  induction e with
  | var x => rw [aeval_X]; exact hy x
  | scalar c => simp
  | add _ _ ih jh => rw [map_add]; exact (totalDegree_add ..).trans (by omega)
  | sub _ _ ih jh => rw [map_sub]; exact (totalDegree_sub ..).trans (by omega)
  | mul _ _ ih jh => rw [map_mul]; exact (totalDegree_mul ..).trans (by omega)
  | @sum I S w d s p _ ih =>
    rw [map_sum]
    apply totalDegree_finsetSum_le
    intro i hi
    exact (ih i hi).trans ((Nat.le_mul_of_pos_left _ (card_pos.mpr ⟨i,hi⟩)).trans
      (Nat.le_succ _))
  | @prod I S w d s p _ ih =>
    rw [map_prod]
    apply (totalDegree_finsetProd S _).trans
    exact (sum_le_sum ih).trans (by simp)
  | relax _ _ _ hs ih => exact ih.trans hs

theorem Expr.degree {p : MvPolynomial σ F} (e : Expr F σ t d s p) :
    p.totalDegree ≤ s := by
  simpa [aeval_X_left] using e.eval_degree (fun i => X i) (fun _ => by simp)

/-- In particular the family on the right side of Definition 4.15
automatically satisfies the p-family conditions in Definition 4.11. -/
theorem Test.weight_bound (G : Test F t) :
    ∃ u : ℕ → ℕ, PolynomiallyBounded u ∧ ∀ n k, (G.weight n k).totalDegree ≤ u (n+k) := by
  obtain ⟨d,s,hs,e⟩ := G.computes
  obtain ⟨A,b,h⟩ := hs.exists_global_bound
  refine ⟨_,(const A).mul (succ.pow b),fun n k => totalDegree_finsetSum_le ?_⟩
  intro S _
  refine ((e n).eval_degree _ ?_).trans ((h n).trans ?_)
  · rintro (i|j) <;> simp only [bits]
    · simp
    · split <;> simp
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

abbrev Test.asFamily (G : Test F t) : Family F where
  Var := G.A
  value := G.weight
  variable_count := G.first
  degree := G.weight_bound

theorem identity_sub (G : Test F t) : Sub G.asFamily G := by
  refine ⟨_,fun _ => 1,fun k => k,PolynomiallyBounded.id,_,_,
    FptBound.const 1,FptBound.const 0,fun n k => ?_⟩
  rw [Nat.mul_one]
  refine ⟨k,fun i => X i,le_rfl,fun _ => by simp [circuitSize_X],?_⟩
  rw [aeval_X_left]
  rfl

abbrev trivialTest (F : Type) [Field F] (t : ℕ) : Test F t where
  A := fun _ => Unit
  B := fun _ => Empty
  p := fun _ => X (.inl ())
  first := const _
  second := const _
  degree := const _
  computes := ⟨0,_,const 1,fun _ => (Expr.var _).relax (Nat.zero_le _) le_rfl le_rfl⟩

/-- The substitution itself can supply the entire input polynomial. -/
theorem inclusion (F : Type) [Field F] (t : ℕ) : VFPT F ⊆ VW F t := by
  intro P small
  obtain ⟨p,hp,h⟩ := P.degree
  refine ⟨trivialTest F t, _,fun _ => 1,fun _ => 0,PolynomiallyBounded.id,
    _,_,FptBound.sum hp h,small,fun n k => ?_⟩
  refine ⟨0,fun _ => P.value n k,le_rfl,fun _ => ⟨le_rfl,le_rfl⟩,?_⟩
  rw [Test.weight,powersetCard_zero,sum_singleton]
  change aeval (fun _ : Unit => P.value n k) (aeval (bits F Unit (∅ : Finset Empty)) (X (.inl ()))) = _
  rw [aeval_X,bits,aeval_X]

theorem inclusion_deg (F : Type) [Field F] (t : ℕ) : VFPTdeg F ⊆ VWdeg F t :=
  fun _ h => ⟨inclusion F t h.1,h.2⟩

end TensorFrontier.Param
