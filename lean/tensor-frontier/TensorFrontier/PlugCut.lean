import TensorFrontier.PlugUpper

/-! # Extending any source cut and attaining the upper bound -/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic

namespace Girth
variable {g : ℕ} {X V : Type}

variable (G : Network V) (D : Plug X)
  (v : V) (l : Line) {d : Vertex V X → Vertex V X → ℝ}

open Node Plug

def paint (c : V → Bool) (v : V) (b : Bool) := if b then c v else !c v

def extendCut (c : V → Bool) : Vertex V X → Bool
  | (v,.inl x) => paint c v x.shore
  | (v,.inr (_,b,_)) => paint c v b

@[simp] theorem ends (c : V → Bool) (b : Bool) :
    extendCut (X := X) c (endAt v l b) = paint c v b := by
  change paint c v (entry (.inr (l,b))).1.shore = _
  rw [shores]

@[simp] theorem sides (c : V → Bool) (b : Bool) (x : X) :
    extendCut c (shore v l b x) = paint c v b := rfl

theorem full_zero (c : V → Bool) (x : X) :
    outerZero D v l (cut (extendCut c)) x = 1 := by
  unfold outerZero source cut
  split <;> simp only [ends,sides]
  all_goals cases e : c v <;> simp [paint,bit,e]

variable [Fintype X] [Fintype V]

omit [Fintype V] in
theorem full_line (c : V → Bool) :
    cost D v l (cut (extendCut c)) = capacity X := by
  have e (x y : X) : cut (extendCut c) (shore v l true x) (shore v l false y) = 1 := by
    cases ec : c v <;> simp [cut,paint,bit,ec]
  have b : cut (extendCut c) (shore v l true D.origin) (endAt v l false) = 1 := by
    cases ec : c v <;> simp [cut,paint,bit,ec]
  change (∑ x, outerZero D v l (cut (extendCut c)) x) +
    (∑ x, cut (extendCut c) (shore v l true x) (shore v l false (D.link 1 x))) +
    (∑ x, cut (extendCut c) (shore v l true x) (shore v l false (D.link 2 x))) +
    cut (extendCut c) (shore v l true D.origin) (endAt v l false) = _
  simp only [e,b,full_zero,sum_const,card_univ,nsmul_eq_mul,capacity]
  ring

omit [Fintype V] in
theorem full_block (c : V → Bool) : internal D v (cut (extendCut c)) = overhead X := by
  rw [internal]
  simp_rw [full_line]
  rw [sum_const,card_univ,card_line,nsmul_eq_mul,overhead]
  norm_num

theorem lifted (c : V → Bool) :
    (replace G D).value (extendCut c) =
      overhead X * Fintype.card V + G.value c := by
  rw [Network.value,split_score G D (cut_cat _).valid]
  simp_rw [full_block]
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]
  rfl

theorem lower : result G X ≤ (replace G D).maxCut := by
  rw [result,Network.maxCut,← lifted G D]
  exact Network.cut_le ..

variable [Nonempty V]

theorem cut_eq : (replace G D).maxCut = result G X :=
  le_antisymm (upper G D _ (cut_cat _).valid) (lower G D)

theorem cat_eq : (replace G D).kappa = result G X :=
  (replace G D).sandwiched CAT cut_cat (fun _ => CAT.valid) (lower G D) (upper G D)

theorem ptolemy_eq : (replace G D).kappaP = result G X :=
  (replace G D).sandwiched Valid (fun c => (cut_cat c).valid)
    (fun _ => id) (lower G D) (upper G D)

end Girth

end TensorFrontier.Cubic
