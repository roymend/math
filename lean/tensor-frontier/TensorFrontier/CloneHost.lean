import TensorFrontier.CloneFibers
import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# Padded hosts for subgraph polynomials

A pattern has no isolated vertices. Setting all entries meeting unused
positions to zero restricts both injections to the chosen host.
The scalar normalization will be allowed to be any nonzero constant.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj

variable {A B X Y R F : Type} {n m : ℕ}

private theorem sum_pad [Fintype A] [Fintype X] [Fintype Y] [AddCommMonoid R]
    (e : X ↪ Y) (g : (A ↪ Y) → R)
    (h : ∀ f, g f ≠ 0 → ∀ i, f i ∈ Set.range e) :
    (∑ f, g f) = ∑ f : A ↪ X, g (f.trans e) := by
  let p := fun f : A ↪ X => f.trans e
  have inj : Function.Injective p := by
    intro a b q
    exact Function.Embedding.ext fun i => e.injective (DFunLike.congr_fun q i)
  rw [← sum_image (f := g) (g := p) inj.injOn]
  refine (sum_subset (subset_univ _) ?_).symm
  intro f _ hf
  by_contra hne
  choose k hk using h f hne
  let a : A ↪ X := ⟨k,fun i j b => f.injective (by rw [← hk i,← hk j,b])⟩
  exact hf (mem_image.mpr ⟨a,mem_univ _,Function.Embedding.ext hk⟩)

def pad [Zero R] (e : A ↪ X) (f : B ↪ Y) (Z : A → B → R) (i : X) (j : Y) :=
  if p : i ∈ Set.range e then
    if q : j ∈ Set.range f then Z p.choose q.choose else 0
  else 0

theorem pad_apply [Zero R] (e : A ↪ X) (f : B ↪ Y) (Z : A → B → R) (i : A) (j : B) :
    pad e f Z (e i) (f j) = Z i j := by
  have p : e i ∈ Set.range e := ⟨i,rfl⟩
  have q : f j ∈ Set.range f := ⟨j,rfl⟩
  simp [pad,p,q]

variable (G : Pattern)

def evaluate [Fintype X] [Fintype Y] [CommSemiring R] (Z : X → Y → R) :=
  ∑ f : G.L ↪ X, ∑ g : G.R ↪ Y, ∏ e, Z (f (G.left e)) (g (G.right e))

def poly (F : Type) [Field F] (n m : ℕ) : MvPolynomial (Fin n × Fin m) F :=
  evaluate G (fun i j => MvPolynomial.X (i,j))

variable [Fintype A] [Fintype B] [Fintype X] [Fintype Y] [CommSemiring R]

theorem padded (e : A ↪ X) (f : B ↪ Y) (Z : A → B → R) :
    evaluate G (pad e f Z) = evaluate G Z := by
  have closed (x : G.L ↪ X) (y : G.R ↪ Y)
      (h : (∏ a, pad e f Z (x (G.left a)) (y (G.right a))) ≠ 0) (a : G.E) :
      x (G.left a) ∈ Set.range e ∧ y (G.right a) ∈ Set.range f := by
    have p : pad e f Z (x (G.left a)) (y (G.right a)) ≠ 0 := by
      intro q; exact h (prod_eq_zero (mem_univ a) q)
    unfold pad at p
    split_ifs at p with u v <;> first | exact ⟨u,v⟩ | contradiction
  unfold evaluate
  rw [sum_pad e]
  · refine sum_congr rfl fun x _ => ?_
    rw [sum_pad f]
    · exact sum_congr rfl fun y _ => prod_congr rfl fun a _ => pad_apply _ _ _ _ _
    intro y h j
    obtain ⟨a,rfl⟩ := G.right_surj j
    exact (closed _ _ h a).2
  intro x h i
  obtain ⟨a,rfl⟩ := G.left_surj i
  obtain ⟨y,_,q⟩ := exists_ne_zero_of_sum_ne_zero h
  exact (closed _ _ q a).1

theorem block_sum (d : A → ℕ) (b : B → ℕ) (Y : A → B → R) :
    evaluate G (fun i : copies d => fun j : copies b => Y i.1 j.1) =
    ∑ f : G.L → A, ∑ g : G.R → B,
      (multiplicity d f : R) * (multiplicity b g : R) *
        ∏ e, Y (f (G.left e)) (g (G.right e)) := by
  let w (f : G.L → A) (g : G.R → B) := ∏ e, Y (f (G.left e)) (g (G.right e))
  refine (count_sum d (fun f => ∑ g : G.R ↪ copies b, w f (labels g))).trans ?_
  refine sum_congr rfl fun f _ => ?_
  rw [count_sum b (w f),mul_sum]
  exact sum_congr rfl fun g _ => (mul_assoc _ _ _).symm

open MvPolynomial
variable [Field F] {σ : Type}

theorem read_poly (Z : Fin n → Fin m → MvPolynomial σ F) :
    aeval (fun p : Fin n × Fin m => Z p.1 p.2) (poly G F n m) = evaluate G Z := by
  simp only [poly,evaluate,map_sum,map_prod,aeval_X]

omit [Fintype X] [Fintype Y] in
theorem pad_degree (e : A ↪ X) (f : B ↪ Y) (Z : A → B → MvPolynomial σ F)
    (h : ∀ i j, (Z i j).totalDegree ≤ 2) (i : X) (j : Y) :
    (pad e f Z i j).totalDegree ≤ 2 := by
  unfold pad
  split_ifs
  · exact h _ _
  all_goals simp

end TensorFrontier.Hom.Inj
