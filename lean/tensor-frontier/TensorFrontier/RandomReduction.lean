import TensorFrontier.CubicHardness

/-!
# Preserving randomized reductions without using new random bits

Berman and Karpinski, ECCC TR01-053, p. 9, define Eq-reductions
using randomized maps. Theorems below keep track of this possibility.
A random tape has polynomial length. We count strings on which the
promise and the correct answer both hold.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Hardness

variable {A B : Type}

def successful (t : ℕ) (L : Set Binary) (p : Problem A)
    (f : List (Option Bool) → List A) (x : Binary) :=
  univ.filter (fun bits : Fin t → Bool =>
    p (f (pair x (List.ofFn bits))) (decide (x ∈ L)))

def RandomReduction [Finite A] (L : Set Binary) (p : Problem A) :=
  ∃ (f : List (Option Bool) → List A) (k d : ℕ), Poly f ∧
    ∀ x : Binary,
      let t := timeBound k d x.length
      2 * Fintype.card (Fin t → Bool) ≤ 3 * (successful t L p f x).card

def RandomHard [Finite A] (p : Problem A) :=
  ∀ L, InNP L → RandomReduction L p

theorem RandomHard.map [Finite A] [Finite B] {p : Problem A} {q : Problem B}
    (h : RandomHard p) (s : A → B)
    (tr : ∀ w b, p w b → q (w.map s) b) : RandomHard q := by
  intro L np
  obtain ⟨f,k,d,hf,good⟩ := h L np
  refine ⟨_,k,d,hf.rename s,fun x => ?_⟩
  refine (good x).trans (Nat.mul_le_mul_left 3 (card_le_card ?_))
  intro bits hb
  rw [successful,mem_filter] at hb ⊢
  exact ⟨hb.1,tr _ _ hb.2⟩

variable (F : Type*) [Field F] (m : Measure)

theorem triangle_random (bk : RandomHard Source) : RandomHard (TriangleProblem F m) :=
  bk.map _ (triangle_map F m)

theorem girth_random (bk : RandomHard Source) {g : ℕ} (hg : 0 < g) :
    RandomHard (GirthProblem F m g) :=
  bk.map _ (girth_map F m hg)

end TensorFrontier.Cubic.Hardness
