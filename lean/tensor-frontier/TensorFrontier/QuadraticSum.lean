import TensorFrontier.Quadratic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators

/-! # Combining lists of low-degree substitutions -/
noncomputable section
open Finset MvPolynomial
open scoped Classical BigOperators
namespace TensorFrontier.Quadratic

variable {F I σ τ : Type} [Field F] [Infinite F] {N M : ℕ} {p : MvPolynomial σ F}
  {g : MvPolynomial τ F}

omit [Infinite F] in
theorem singleton (y : σ → MvPolynomial τ F) (h : ∀ i, (y i).totalDegree ≤ 2) :
    Quadratic 1 p (aeval y p) :=
  ⟨{0},fun _ => 1,fun _ => y,by simp,fun _ => h,by simp⟩

theorem indexed [Fintype I] (w : I → F) (y : I → σ → MvPolynomial τ F)
    (h : ∀ i j, (y i j).totalDegree ≤ 2) (hn : Fintype.card I ≤ N)
    (e : g = ∑ i, C (w i) * aeval (y i) p) : Quadratic N p g := by
  let m : I ↪ ℕ := ⟨fun i => (Fintype.equivFin I i).val,
    Fin.val_injective.comp (Fintype.equivFin I).injective⟩
  let f := m.trans (Infinite.natEmbedding F)
  let a (t : F) := if b : t ∈ Set.range f then w b.choose else 0
  let Y (t : F) (j : σ) := if b : t ∈ Set.range f then y b.choose j else 0
  refine ⟨univ.map f,a,Y,by simpa using hn,?_,?_⟩
  · intro t j
    unfold Y
    split
    · exact h _ _
    · simp
  rw [sum_map,e]
  apply sum_congr rfl
  intro i _
  have k : Y (f i) = y i := by funext j; simp [Y]
  simp [k,a]

theorem combine (S : Finset I) (w : I → F) (q : I → MvPolynomial τ F)
    (h : ∀ i ∈ S, Quadratic N p (q i)) (e : g = ∑ i ∈ S, C (w i)* q i)
    (bound : S.card*N ≤ M) : Quadratic M p g := by
  choose T c y hT hy eq using (fun i : S => h i i.2)
  let J := Σ i : S, ↥(T i)
  refine indexed (I := J) (fun z => w z.1 * c z.1 z.2)
    (fun z => y z.1 z.2) (fun z => hy _ _) ?_ ?_
  · unfold J
    rw [Fintype.card_sigma]
    refine le_trans (sum_le_sum (fun i (_ : i ∈ univ) => show Fintype.card (↥(T i)) ≤ N from
      by simpa using hT i)) ?_
    simpa using bound
  · rw [e,← S.sum_coe_sort, Fintype.sum_sigma]
    apply sum_congr rfl
    intro i _
    rw [eq i,mul_sum,← (T i).sum_coe_sort]
    exact sum_congr rfl fun j _ => by rw [map_mul,mul_assoc]

omit [Infinite F] in
theorem scale_source (h : Quadratic N p g) {a : F} (ha : a ≠ 0) :
    Quadratic N (C a * p) g := by
  obtain ⟨S,c,y,hs,hy,e⟩ := h
  refine ⟨S,fun i => c i/a,y,hs,hy,?_⟩
  rw [e]
  exact sum_congr rfl fun i _ => by
    rw [map_mul,aeval_C,← mul_assoc]
    change _ = C (c i/a) * C a * _
    rw [← map_mul,div_mul_cancel₀ _ ha]

end TensorFrontier.Quadratic
