import PrimeBounds.Reduction
import PrimeBounds.Menu

/-! # The ordered reduction for the alternating word -/
noncomputable section
open scoped Classical BigOperators
namespace PrimeBounds
namespace Path
open Circuit.Solve
variable {k : ℕ}

open Circuit

variable {N K : Type} [Field K] [Fintype N] [DecidableEq N]

theorem word_bound {b cap m s : ℕ} (hc : 0 < cap) (hb : cap < b*b)
    (hn : b+b+(2*k+2)*m ≤ Fintype.card N)
    (hw : 6*s + 2*Fintype.card N ≤ (2*k+1)*cap)
    {T : Set (FieldOf K N)} (run : Run (still K (Data N)) (start K (Data N)) s T)
    {x : N → FieldOf K N} (hx : Solves x) (i : N) (hi : x i ∈ T) :
    ∃ (H : Type) (_ : Fintype H), Fintype.card H ≤ 12*s + 4*Fintype.card N ∧
      Expansion (H:=H) (menu k) (word (order k) (Over K N) (L:=Fin m)) := by
  let ord : LinearOrder (Slot k) :=
    { LinearOrder.lift' (order k) (order k).injective with
      toDecidableEq := inferInstance
      compare := fun a b => compare (order k a) (order k b)
      compare_eq_compareOfLessAndEq := by
        intro a b
        rw [LinearOrder.compare_eq_compareOfLessAndEq]
        simp only [compareOfLessAndEq,EmbeddingLike.apply_eq_iff_eq]
        rfl }
  exact reduction (order k) (policy k) (by omega) hc hb hn hw run hx i hi

end Path
end PrimeBounds
