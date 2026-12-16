import TensorFrontier.Transfer

/-!
# Combining independently approximated homogeneous components

An affine translation is polynomial, so one can take the two
closures in a sum successively. This argument needs no passage
from the Zariski closure to sequences.
-/
noncomputable section
open OAI OAI.Hierarchy OAI.Computability.VPVNP
open Finset MvPolynomial
open scoped Classical BigOperators
namespace TensorFrontier
open OAI.Computability.BorderVNP
namespace Model
variable {F K σ τ : Type} [Field F] [Field K] [Fintype σ] [Fintype τ]
  {m : Model} {s t d D : ℕ} {p : MvPolynomial σ F}


theorem closed_add {I : Type} {A B Z : Set (I → K)} {a b : I → K}
    (ha : a ∈ imageClosure A) (hb : b ∈ imageClosure B)
    (sum : ∀ x ∈ A, ∀ y ∈ B, x+y ∈ Z) : a+b ∈ imageClosure Z := by
  have right (x : I → K) (hx : x ∈ A) : x+b ∈ imageClosure Z := by
    let f (i) : MvPolynomial I K := C (x i) + X i
    have eq : (fun i => eval b (f i)) = x+b := by ext; simp [f]
    rw [← eq]
    apply imageClosure_mono _ (imageClosure_polynomial hb f)
    rintro _ ⟨y,hy,rfl⟩
    simpa [f,Pi.add_def] using sum x hx y hy
  let g (i) : MvPolynomial I K := X i + C (b i)
  have eq : (fun i => eval a (g i)) = a+b := by ext;simp [g]
  rw [← eq,← imageClosure_idem Z]
  apply imageClosure_mono _ (imageClosure_polynomial ha g)
  rintro _ ⟨x,hx,rfl⟩
  simpa [g,Pi.add_def] using right x hx

def attainable (m : Model) (D s : ℕ) (p : MvPolynomial σ K) :=
  vector D p ∈ imageClosure (vector D '' {q | Build m ∅ s q})

omit [Fintype σ] in
theorem vector_add (D : ℕ) (f g : MvPolynomial σ K) :
    vector D (f+g) = vector D f + vector D g := by
  ext; simp [vector]

omit [Fintype σ] in
theorem attainable.add {p q : MvPolynomial σ K} (h : m.attainable D s p)
    (k : m.attainable D t q) : m.attainable D (s+t+1) (p+q) := by
  unfold attainable at *
  rw [vector_add]
  apply closed_add h k
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  exact ⟨_,Build.add hx hy,vector_add ..⟩

omit [Fintype σ] in
theorem attainable.sum {I : Type} {f : I → MvPolynomial σ K} (T : Finset I)
    (h : ∀ i ∈ T, m.attainable D s (f i)) :
    m.attainable D (T.card * (s+1)) (∑ i ∈ T, f i) := by
  induction T using Finset.induction_on with
  | empty =>
    rw [card_empty,zero_mul,sum_empty]
    exact subset_imageClosure _ ⟨_,Build.nil _,rfl⟩
  | @insert i T hi ih =>
    rw [card_insert_of_notMem hi,sum_insert hi,Nat.succ_mul,
      show T.card*(s+1)+(s+1)=s+T.card*(s+1)+1 by omega]
    exact (h i (mem_insert_self ..)).add (ih (fun _ t => h _ (mem_insert_of_mem t)))

def fillCoeff (d D : ℕ) (j : Window σ D) : MvPolynomial (DegreeMonomial σ d) K :=
  if h : j.1.degree = d then X ⟨j.1,h⟩ else 0

omit [Fintype σ] in
theorem fill_eq (d D : ℕ) (q : MvPolynomial σ K) :
    (fun j => eval (coeffVector d q) (fillCoeff d D j)) =
      vector D (homogeneousComponent d q) := by
  funext j
  simp only [fillCoeff,vector,coeff_homogeneousComponent]
  by_cases e : j.val.degree = d
  · rw [dite_eq_left e,ite_eq_left e]
    change eval (coeffVector d q) (X (⟨j.1,e⟩ : DegreeMonomial σ d)) =
      coeffVector d q ⟨j.1,e⟩
    exact eval_X _
  · rw [dite_eq_right e,map_zero,ite_eq_right e]

theorem border.component {W : ℕ} (h : m.border d s p) (le : d ≤ D) :
    m.attainable W (simBound (Fintype.card σ) (singleCost s D))
      (homogeneousComponent d (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) p)) := by
  unfold attainable
  rw [← fill_eq]
  apply imageClosure_mono _ (imageClosure_polynomial h (fillCoeff d W))
  rintro _ ⟨q,⟨g,hg,rfl⟩,rfl⟩
  exact ⟨_,(computes.component hg le).construct,(fill_eq d W g).symm⟩

def componentCost (v s D : ℕ) := 2+3*((D+1)*(simBound v (singleCost s D)+1))

theorem assemble (hp : p.totalDegree ≤ D) (h : ∀ d ≤ D, m.border d s p) :
    m.through D (componentCost (Fintype.card σ) s D) p := by
  let f := MvPolynomial.map (algebraMap F (AlgebraicClosure F)) p
  have l := attainable.sum (m := m) (range (D+1)) (f := fun d => homogeneousComponent d f)
    (fun d hd => (h d (Nat.le_of_lt_succ (mem_range.mp hd))).component
      (D := D) (W := D) (Nat.le_of_lt_succ (mem_range.mp hd)))
  rw [card_range,← clip,clip_eq (p := f) (by unfold f;rw [degree_map];exact hp)] at l
  apply imageClosure_mono _ l
  exact Set.image_mono fun _ h => realize h

end Model
end TensorFrontier
