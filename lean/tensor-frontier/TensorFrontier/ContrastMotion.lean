import TensorFrontier.ContrastFilter

/-! # Moving a block by independent permutations of its two alphabets -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj.Saturated

open MvPolynomial
variable {X Y σ F : Type} [Fintype X] [Fintype Y] [Field F]
  {M : X → Y → Bool} {k q : ℕ} (A : Side M k q) (B : Side (Function.swap M) k q)
  (o : Fin k) (T U : Table k q σ F)

omit [Fintype X] [Fintype Y] in
theorem move_pulse (p : Equiv.Perm X) (r : Equiv.Perm Y) (x y a b) (w : MvPolynomial σ F) :
    pulse (p x) (r y) (p a,r b) w = pulse x y (a,b) w := by simp [pulse]

variable (f g : Renaming k q)

theorem move_corners (i j u v x y) (w : MvPolynomial σ F) :
    corners A B i j (f i u) (g j v) (A.rename f x,B.rename g y) w =
      corners A B i j u v (x,y) w := by
  unfold corners
  conv_lhs => rw [← A.rename_pos f,← B.rename_pos g,← A.rename_ref f,← B.rename_ref g]
  simp only [move_pulse]

theorem move_response (i j : Fin k) (x y)
    (h : ∀ u v, T (i,u) (j,v) = U (i,f i u) (j,g j v)) :
    response A B T i j (x,y) = response A B U i j (A.rename f x,B.rename g y) := by
  unfold response
  refine Fintype.sum_equiv (f i) _ _ fun u => Fintype.sum_equiv (g j) _ _ fun v => ?_
  rw [h,move_corners]

theorem move_input (x y) (W : Finset (Pair k)) (t : F)
    (h : ∀ u v, T (A.color o x,u) (B.color o y,v) =
      U (A.color o x,f (A.color o x) u) (B.color o y,g (B.color o y) v)) :
    input A B o T W t (x,y) = input A B o U W t (A.rename f x,B.rename g y) := by
  simp only [input,part,tag,balanced,tint,A.equivariant,B.equivariant]
  rw [move_response A B T U f g _ _ _ _ h]
  rfl

end TensorFrontier.Hom.Inj.Saturated
