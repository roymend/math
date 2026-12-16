import TensorFrontier.RunWords
import TensorFrontier.TimeBound

/-!
# Postcomposing a reduction with a machine correct on the promise

On inputs outside the promise the second machine needs no guarantee.
The first machine's total time bound also controls the length of its
output, so the running time of the full reduction is polynomial.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Hardness

open Machine

variable {A B : Type} [Finite A] [Finite B] {P : Problem A} {Q : Problem B}

theorem NPHard.post (source : NPHard P) (N : Machine A B) (k d : ℕ)
    (valid : ∀ x b, P x b →
      ∃ y, Q y b ∧ ∃ t ≤ timeBound k d x.length, N.eval t x = some y) :
    NPHard Q := by
  let : Fintype A := Fintype.ofFinite A
  let : Fintype B := Fintype.ofFinite B
  intro L np
  obtain ⟨f,⟨M,a,e,hM⟩,good⟩ := source L np
  choose g hg using fun x => valid (f x) _ (good x)
  have T := PolynomialTime.basic a e
  have U := (PolynomialTime.const M.cap).mul T
  have H := ((((PolynomialTime.const 2).mul (PolynomialTime.arg.add U)).add
    (PolynomialTime.const 4)).mul T).add (PolynomialTime.eval k d U)
  obtain ⟨c,j,h⟩ := H
  refine ⟨g,⟨M.pipe N,c,j,fun x => ?_⟩,fun x => (hg x).1⟩
  obtain ⟨t,ht,out⟩ := (hg x).2
  have bound := M.output_bound (hM x)
  have hs := M.eval_pipe N (hM x) out
  apply (M.pipe N).fuel hs
  apply le_trans _ (h x.length)
  exact Nat.add_le_add_left (le_trans ht (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.succ_le_succ bound) d))) _

end TensorFrontier.Cubic.Hardness
