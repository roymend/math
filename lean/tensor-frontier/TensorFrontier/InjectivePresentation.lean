import TensorFrontier.QuotientSum
import TensorFrontier.CoverPlans
import TensorFrontier.CountingPlan
import TensorFrontier.Representations

/-!
# The matching obstruction in all homomorphism expansions

One direction uses quotients. Conversely, even a very long expansion
of bounded width is invariant under counting equivalence. The parity
obstruction therefore applies without any absolute volume bound.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj
open MvPolynomial
variable {G : Pattern} {n k : ℕ} {m : Model} {F : Type} [Field F]

theorem Cover.Pins.width (p : Cover.Pins G) (m : Model) :
    G.Width m (p.L.card+p.R.card+1) := by
  let S : Finset G.V := (p.L.image Sum.inl) ∪ (p.R.image Sum.inr)
  have c : Cover.Covers S := by
    rintro a b ⟨e,eq⟩
    have h : G.Lend e ∈ S ∨ G.Rend e ∈ S :=
      (p.hit e).imp (fun i => mem_union_left _ (mem_image_of_mem _ i))
        (fun j => mem_union_right _ (mem_image_of_mem _ j))
    rcases eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h
    · exact h.symm
  have bound : S.card ≤ p.L.card + p.R.card :=
    (card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le)
  exact (c.width m).larger (Nat.succ_le_succ bound)

theorem presentation (b : ¬ Matching G k) (c : F) (n : ℕ) (m : Model) :
    Presented m (2*k+1) (C c * poly G F n n) := by
  obtain ⟨p,l,r⟩ := Cover.pins b
  refine ⟨_,_,_,_,Merge.expansion G c n,fun D => ?_⟩
  obtain ⟨q,t,u⟩ := Merge.pin_image G p D
  exact (q.width m).larger (by omega)

variable [CharZero F]

theorem invariant {p : MvPolynomial (Fin n × Fin n) F}
    (h : Presented m k p) {X Y : Counting.Table n n} (e : Counting.Indist (k+1) X Y) :
    Pattern.Logic.read F X p = Pattern.Logic.read F Y p := by
  obtain ⟨I,inst,P,c,rfl,a⟩ := h
  rw [source,map_sum,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul,map_mul,Pattern.Logic.eval_width (a i) e]
  simp [Pattern.Logic.read]

theorem read_poly_rat (F : Type) [Field F] [CharZero F] (G : Pattern)
    (X : Counting.Table n n) :
    Pattern.Logic.read F X (poly G F n n) = (evaluate G X : ℚ) := by
  simp only [Pattern.Logic.read,poly,evaluate,map_sum,map_prod,eval_X,Rat.cast_sum,Rat.cast_prod]

theorem logic_of_presentation {c : F} (hc : c ≠ 0)
    (h : Presented m k (C c * poly G F n n)) :
    Counting.WidthLE (k+1) (fun X : Counting.Table n n => evaluate G X) := by
  intro X Y same
  have t := invariant h same
  rw [map_mul,map_mul,read_poly_rat,read_poly_rat] at t
  simp only [Pattern.Logic.read,eval_C,mul_right_inj' hc] at t
  exact Rat.cast_injective (α := F) t


end TensorFrontier.Hom.Inj
