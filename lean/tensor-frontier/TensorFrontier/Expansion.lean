import TensorFrontier.Entries

/-! # Summing the sign and tag coordinates of a placement -/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom

open Net
namespace Kit
variable (D : Kit)
open MvPolynomial
variable {K : Type} [Field K] {P : Pattern}
variable (d : ℕ) (w : D.Hist) (t : D.Tags → K) (ξ : K)

theorem flag_prod {R : Type} [CommMonoid R] (f : P.Flag → R) :
    ∏ i, f i = (∏ e, f (e,false)) * ∏ e, f (e,true) := by
  rw [Fintype.prod_prod_type,← prod_mul_distrib]
  apply prod_congr rfl
  intro e _
  rw [Fintype.prod_bool,mul_comm]

variable (x : P.V → D.Base) (a : D.S.Act P) (z : D.Bits x) (y : P.V → Fin D.extra)

def output (K : Type) [Field K] :=
  ∏ i : P.Flag, D.emit K w (x (P.endpoint i)) (a i.1)

theorem term_good (h : Valid (D.roles x) a) :
    D.term d w t ξ (D.place x z y) a =
      C (eval t (D.tagProduct K x y) * ξ ^ D.cost d w x a *
        phase K (D.roles x) a z) * D.output w x a K := by
  have perm (i : P.E) : D.permitted (D.place x z y (.inl (P.left i)))
      (D.place x z y (.inr (P.right i))) (a i) := ⟨h (i,false),h (i,true)⟩
  simp only [term,piece,perm,↓reduceIte,prod_mul_distrib,← map_prod,prod_pow_eq_pow_sum,
    output,phase,flag_prod,tagProduct,cost]
  rw [map_prod]
  simp only [eval_X]
  rfl

theorem term_bad (h : ¬Valid (D.roles x) a) :
    D.term d w t ξ (D.place x z y) a = 0 := by
  obtain ⟨⟨i,b⟩,no⟩ := not_forall.mp h
  apply prod_eq_zero (mem_univ i)
  unfold piece
  apply ite_eq_right
  intro ok
  cases b
  · exact no ok.1
  · exact no ok.2

def raw (c : K) :=
  if Valid (D.roles x) a ∧ Balanced (D.roles x) a then
    C (c * (mass (D.roles x) : K) * eval t (D.tagSum K x)) * D.output w x a K
  else 0

theorem expansion (c : K) :
    C c * (∑ z, ∑ y, D.term d w t ξ (D.place x z y) a) =
      C (ξ ^ D.cost d w x a) * D.raw w t x a c := by
  by_cases h : Valid (D.roles x) a
  · have atBits (z : D.Bits x) :
        (∑ y, D.term d w t ξ (D.place x z y) a) =
        C (eval t (D.tagSum K x) * ξ ^ D.cost d w x a *
          phase K (D.roles x) a z) * D.output w x a K := by
      simp only [tagSum,map_sum,sum_mul,D.term_good d w t ξ x a _ _ h]
    simp_rw [atBits]
    rw [← sum_mul,← map_sum]
    erw [← mul_sum,phase_sum K (D.roles x) a]
    rw [raw]
    by_cases b : Balanced (D.roles x) a
    · rw [ite_eq_left b,ite_eq_left ⟨h,b⟩]
      simp only [map_mul]
      ring
    · simp [b]
  · simp [D.term_bad d w t ξ x a _ _ h,raw,h]

variable {n : ℕ} (f : D.Pos ↪ Fin n)

theorem expand_source {T : Type} [Fintype T] (G : T → Pattern) (c : T → K) :
    aeval (fun j => D.matrix d w t ξ f j.1 j.2) (source G c n) =
      ∑ i, ∑ p : D.Choice (G i), C (ξ ^ D.cost d w p.1 p.2) * D.raw w t p.1 p.2 (c i) := by
  change eval₂ C (fun j => D.matrix d w t ξ f j.1 j.2) (source G c n) = _
  rw [eval_source,combination]
  apply sum_congr rfl
  intro i _
  rw [D.expand,Fintype.sum_prod_type]
  simp only [Function.comp_apply,mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro a _
  rw [← D.expansion]
  simp only [mul_sum]

end Kit
end TensorFrontier.Hom
