import TensorFrontier.ParityCopies

/-!
# The rational matrices used in interpolation

All copies of an active symbol have the same size on each side.
The game survives the affine substitution, disabled color pairs,
inactive copies and the extra all-zero rows or columns.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj.Parity

open MvPolynomial
variable {d k n m : ℕ} {p r : param} (o : Fin k)
  (e : Token k p ↪ Fin n) (f : Token k r ↪ Fin m)
  (c : Row k) (W : Finset (Pair k)) (u : ℚ)

def scalar (x : Token k p) (y : Token k r) : ℚ :=
  eval (fun _ : Unit => (0 : ℚ)) (tested (test c) W u x.1 y.1)

theorem scalar_eq (x : Token k p) (y : Token k r) :
    C (scalar c W u x y) = tested (test c) W u x.1 y.1 := by
  unfold scalar tested
  split
  · rcases x with ⟨_|x,t⟩ <;> rcases y with ⟨_|y,s⟩ <;>
      simp only [lookup,test] <;> (try split_ifs) <;> simp
  · simp

theorem compatible_scalar {D : Matrix k} (h : Correct c D) (x : Token k p) (y : Token k r)
    (a : D (hue o x) (hue o y) = D (hue o y) (hue o x)) :
    scalar 0 W u x y = scalar c W u (offset D x) (offset D y) := by
  rcases x with ⟨_|x,t⟩ <;> rcases y with ⟨_|y,s⟩
  · rfl
  · rfl
  · rfl
  have t : test (0 : Row k) x y = test c (move D x) (move D y) := by
    simp only [test,translated h x y a]
  simp only [scalar,tested,offset,pair,lookup,t]
  rfl

def board := pad e f (scalar c W u)

include o in
theorem twin (room : d+1 < k) :
    Counting.Indist d (board e f 0 W u) (board e f c W u) := by
  refine parity_game o (colors o e) (colors o f) c room _ _ ?_
  intro D h a b equal
  change pad e f _ a b = pad e f _ (shift e D a) (shift f D b)
  by_cases i : a ∈ Set.range e
  · obtain ⟨x,rfl⟩ := i
    by_cases j : b ∈ Set.range f
    · obtain ⟨y,rfl⟩ := j
      rw [shade_apply,shade_apply] at equal
      rw [shift_apply,shift_apply,pad_apply,pad_apply]
      exact compatible_scalar o c W u h x y equal
    · rw [shift_apply]
      have t : shift f D b = b := by simp [shift,j]
      rw [t]
      simp [pad,j]
  · have t : shift e D a = a := by simp [shift,i]
    rw [t]
    simp [pad,i]

theorem board_eq (G : Pattern) :
    C (evaluate G (board e f c W u)) = coarse G p r (tested (test c) W u) := by
  rw [board,padded,coarse_eval]
  simp only [evaluate,map_sum,map_prod,scalar_eq]

end TensorFrontier.Hom.Inj.Parity
