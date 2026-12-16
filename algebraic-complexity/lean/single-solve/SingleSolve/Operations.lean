import SingleSolve.Lower
import Mathlib.Tactic.Linarith

namespace SingleSolve
open Matrix OAI.LinearAlgebra.MatrixExponent
noncomputable section
variable {R K : Type} [CommRing R] [Field K] {n : ℕ}

/-- A single straight-line computation over a commutative ring.
An inversion gate includes a witness that its operand is a unit. -/
inductive Plan (S : Set R) : ℕ → Set R → Prop
  | nil : Plan S 0 S
  | add {m T x y} : Plan S m T → x ∈ T → y ∈ T → Plan S (m+1) (insert (x+y) T)
  | sub {m T x y} : Plan S m T → x ∈ T → y ∈ T → Plan S (m+1) (insert (x-y) T)
  | mul {m T x y} : Plan S m T → x ∈ T → y ∈ T → Plan S (m+1) (insert (x*y) T)
  | inv {m T x y} : Plan S m T → x ∈ T → x*y=1 → Plan S (m+1) (insert y T)

variable {S T U : Set R} {l k : ℕ}
theorem Plan.subset (h : Plan S l T) : S ⊆ T := by
  induction h with
  | nil => rfl
  | add _ _ _ ih | sub _ _ _ ih | mul _ _ _ ih | inv _ _ _ ih =>
    exact fun _ hx => .inr (ih hx)

theorem Plan.join (p : Plan S k T) (q : Plan T l U) : Plan S (k+l) U := by
  induction q with
  | nil => exact p
  | add _ x y ih => exact ih.add x y
  | sub _ x y ih => exact ih.sub x y
  | mul _ x y ih => exact ih.mul x y
  | inv _ x e ih => exact ih.inv x e

theorem Plan.specialize (p : Plan S k T) (f : R →+* K) {A : Set K}
    (one : 1 ∈ S) (src : ∀ x ∈ S, f x ∈ A) :
    ∃ B, Run A k B ∧ ∀ x ∈ T, f x ∈ B := by
  induction p with
  | nil => exact ⟨A,.nil,src⟩
  | add _ x y ih =>
    obtain ⟨B,p,h⟩ := ih
    refine ⟨_,p.add (h _ x) (h _ y),?_⟩
    rintro _ (rfl|a)
    · exact .inl (map_add f _ _)
    · exact .inr (h _ a)
  | sub _ x y ih =>
    obtain ⟨B,p,h⟩ := ih
    refine ⟨_,p.sub (h _ x) (h _ y),?_⟩
    rintro _ (rfl|a)
    · exact .inl (map_sub f _ _)
    · exact .inr (h _ a)
  | mul _ x y ih =>
    obtain ⟨B,p,h⟩ := ih
    refine ⟨_,p.mul (h _ x) (h _ y),?_⟩
    rintro _ (rfl|a)
    · exact .inl (map_mul f _ _)
    · exact .inr (h _ a)
  | @inv _ _ x y p hx e ih =>
    obtain ⟨B,r,h⟩ := ih
    have he : f x * f y = 1 := by rw [← map_mul,e,map_one]
    have hn : f x ≠ 0 := left_ne_zero_of_mul_eq_one he
    refine ⟨_,r.div (h _ (p.subset one)) (h _ hx) hn,?_⟩
    rintro _ (rfl|a)
    · exact .inl ((eq_div_iff hn).mpr (by rw [mul_comm,he,map_one]))
    · exact .inr (h _ a)

def Cost (S : Set R) (b : ℝ) (T : Set R) := ∃ k, Plan S k T ∧ (k:ℝ) ≤ b
variable {b c : ℝ}

theorem Cost.subset (h : Cost S b T) : S ⊆ T := by
  obtain ⟨_,p,_⟩ := h; exact p.subset
theorem Cost.join (p : Cost S b T) (q : Cost T c U) : Cost S (b+c) U := by
  obtain ⟨_,r,hr⟩ := p
  obtain ⟨_,s,hs⟩ := q
  exact ⟨_,r.join s,by push_cast; exact add_le_add hr hs⟩
theorem Cost.weaken (p : Cost S b T) (h : b ≤ c) : Cost S c T := by
  obtain ⟨k,p,e⟩ := p; exact ⟨k,p,e.trans h⟩

def Ready {J : Type} (S : Set R) (A : Mat R J) := ∀ i j, A i j ∈ S
theorem Ready.move {J : Type} {M : Mat R J} (h : Ready S M) (p : Cost S b T) :
    Ready T M := fun i j => p.subset (h i j)
def Consts (S : Set R) := ∀ z : ℤ, (z:R) ∈ S
theorem Consts.move (h : Consts S) (p : Cost S b T) : Consts T :=
  fun z => p.subset (h z)
theorem Consts.one (h : Consts S) : 1 ∈ S := by simpa using h 1
theorem Consts.zero (h : Consts S) : 0 ∈ S := by simpa using h 0

lemma transfer {P : Type} [CommRing P] {A B : Set P} (p : Integral.Build A k B)
    (f : P →+* R) (src : ∀ x ∈ A, f x ∈ S) :
    ∃ T, Plan S k T ∧ ∀ x ∈ B, f x ∈ T := by
  induction p with
  | nil => exact ⟨S,.nil,src⟩
  | add _ x y ih =>
    obtain ⟨T,r,h⟩ := ih
    refine ⟨_,r.add (h _ x) (h _ y),?_⟩
    rintro _ (rfl|a)
    · exact .inl (map_add f _ _)
    · exact .inr (h _ a)
  | sub _ x y ih =>
    obtain ⟨T,r,h⟩ := ih
    refine ⟨_,r.sub (h _ x) (h _ y),?_⟩
    rintro _ (rfl|a)
    · exact .inl (map_sub f _ _)
    · exact .inr (h _ a)
  | mul _ x y ih =>
    obtain ⟨T,r,h⟩ := ih
    refine ⟨_,r.mul (h _ x) (h _ y),?_⟩
    rintro _ (rfl|a)
    · exact .inl (map_mul f _ _)
    · exact .inr (h _ a)

def Fast (C t : ℝ) := ∀ n : ℕ, 0 < n → ∃ k, Integral.Computes ℤ n n n k ∧ (k:ℝ) ≤ C*(n:ℝ)^t

lemma fast_exists (ε : ℝ) (he : 0 < ε) : ∃ C, 0 < C ∧ Fast C (9/4+ε) := by
  have h := Integral.arithmetic_upper ℤ (a := 1) (b := 1) (c := 1)
    zero_le_one zero_le_one zero_le_one ε he
  norm_num [Rectangle.U,Rectangle.benchmark,Integral.side,Rectangle.side] at h
  exact h

variable {C t : ℝ}
theorem mm (fast : Fast C t) (hn : 0 < n) (hs : Consts S)
    {A B : Mat R (Fin n)} (ha : Ready S A) (hb : Ready S B) :
    ∃ T, Cost S (C*(n:ℝ)^t) T ∧ Ready T (A*B) := by
  obtain ⟨k,⟨U,p,h⟩,hk⟩ := fast n hn
  let f : Integral.Poly ℤ n n n →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R)
      (Sum.elim (fun ij => A ij.1 ij.2) (fun ij => B ij.1 ij.2))
  have src : ∀ x ∈ Integral.initial ℤ n n n, f x ∈ S := by
    rintro _ (⟨z,rfl⟩|⟨⟨i,j⟩|⟨i,j⟩,rfl⟩)
    · simpa [f,MvPolynomial.algebraMap_eq] using hs z
    · simpa [f,Integral.input,MvPolynomial.eval₂Hom_X'] using ha i j
    · simpa [f,Integral.input,MvPolynomial.eval₂Hom_X'] using hb i j
  obtain ⟨T,r,g⟩ := transfer p f src
  refine ⟨T,⟨k,r,hk⟩,fun i j => ?_⟩
  simpa [Matrix.mul_apply,Integral.output,Integral.input,f,MvPolynomial.eval₂Hom_X'] using
    g _ (h (i,j))
end
end SingleSolve
