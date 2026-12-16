import TensorFrontier.SinglePalette

/-!
# Inclusion-exclusion on the pairs of colors

For a single homomorphism count of a complete bipartite pattern,
the test only needs to switch entries of the input between zero
and one. No coefficient extraction over a larger alphabet is needed.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Rectangular.OnePattern

open TensorFrontier.Hom.Inj
open TensorFrontier.Hom.Inj.Parity (Row Matrix Letter Palette compatible Correct parity_game
  slide move_twice alphabet unpack zero_test translated impossible unitBit)
variable {k d n m : ℕ}

def complete (k : ℕ) : Pattern where
  L := Fin k
  R := Fin k
  E := Pair k
  left := Prod.fst
  right := Prod.snd
  left_surj i := ⟨(i,i),rfl⟩
  right_surj j := ⟨(j,j),rfl⟩

theorem as_sum {A B V : Type} [Fintype A] [Fintype B] [CommSemiring V] (U : A → B → V) :
    (complete k).hom U =
      ∑ x : Fin k → A, ∑ y : Fin k → B, ∏ p : Pair k, U (x p.1) (y p.2) := by
  have same {A : Type} (i j : Fintype A) : @univ A i = @univ A j :=
    congrArg (@univ A) (Subsingleton.elim _ _)
  rw [Pattern.hom]
  refine sum_congr ?_ fun x _ => sum_congr ?_ fun y _ => ?_
  · apply same
  · apply same
  rfl

variable (L : Sites k n) (R : Sites k m) (o : Fin k) (c : Row k)
  (x : Fin k → Fin n) (y : Fin k → Fin m)

def tags (p : Pair k) := some (colors L R o (x p.1) (y p.2))

def good := ∀ i j, edge L R c (x i) (y j)

def visible := good L R c x y ∧ covers (tags L R o x y) univ

theorem weight (W : Finset (Pair k)) :
    (∏ p : Pair k, sample L R o c W (x p.1) (y p.2)) =
      if good L R c x y ∧ ∀ p ∈ univ, enabled W (tags L R o x y p) then 1 else 0 := by
  split
  · rename_i e
    exact prod_eq_one fun p hp => ite_eq_left ⟨e.1 _ _,e.2 _ hp⟩
  rename_i e
  have ne : ¬ ∀ p : Pair k, edge L R c (x p.1) (y p.2) ∧
      enabled W (tags L R o x y p) :=
    fun h => e ⟨fun i j => (h (i,j)).1,fun p _ => (h p).2⟩
  obtain ⟨p,b⟩ := not_forall.mp ne
  exact prod_eq_zero (mem_univ p) (ite_eq_right b)

theorem loss :
    (∑ W : Finset (Pair k), (-1:ℚ)^W.card *
      ∏ p : Pair k, sample L R o c W (x p.1) (y p.2)) =
      if visible L R o c x y then 1 else 0 := by
  by_cases h : good L R c x y
  · simp only [visible,h,true_and]
    rw [← sieve]
    apply sum_congr rfl
    intro W _
    rw [weight]
    by_cases t : ∀ p ∈ univ, enabled W (tags L R o x y p) <;> simp [h,t]
  simp [visible,weight,h]

def colorfulCount :=
  ∑ x : Fin k → Fin n, ∑ y : Fin k → Fin m, if visible L R o c x y then (1:ℚ) else 0

theorem extract :
    (∑ W : Finset (Pair k), (-1:ℚ)^W.card * (complete k).hom (sample L R o c W)) =
      colorfulCount L R o c := by
  simp only [as_sum]
  simp only [mul_sum,colorfulCount]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro x _
  rw [sum_comm]
  exact sum_congr rfl fun y _ => loss L R o c x y

end TensorFrontier.Hom.Rectangular.OnePattern
