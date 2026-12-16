import TensorFrontier.RectClassification
import TensorFrontier.SubgraphLogic

/-!
# Isolated positions and normalization

Embed a simple pattern in a host-sized Boolean matrix. Every
pair of injections occurs the same positive number of times in
its orbit sum. This works over any commutative semiring.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Rectangular

open Inj Inj.Saturated Inj.Cover MvPolynomial
namespace Padding
variable {X Y A R F : Type} [Fintype X] [Fintype Y] [Fintype A] [CommSemiring R]
  [Field F] {G : Pattern}

def matrix (G : Pattern) (x : G.L ↪ X) (y : G.R ↪ Y) (i : X) (j : Y) :=
  decide (∃ e, x (G.left e) = i ∧ y (G.right e) = j)

abbrev Lifts (x z : A ↪ X) := {p : X ↪ X // x.trans p = z}

def repeatCount (x : A ↪ X) := Fintype.card (Lifts x x)

theorem positive (x : A ↪ X) : 0 < repeatCount x :=
  Fintype.card_pos_iff.mpr ⟨⟨Function.Embedding.refl _,Function.Embedding.ext fun _ => rfl⟩⟩

theorem lifts (x z : A ↪ X) : Fintype.card (Lifts x z) = repeatCount x := by
  obtain ⟨u,h⟩ := Equiv.Perm.exists_extending_pair z x z.injective x.injective
  apply Fintype.card_congr
  exact {
    toFun := fun p => ⟨shift u p.val,Function.Embedding.ext fun a => by
      change u ((x.trans p.val) a) = x a
      rw [p.property,h]⟩
    invFun := fun p => ⟨shift u.symm p.val,Function.Embedding.ext fun a => by
      change u.symm ((x.trans p.val) a) = z a
      rw [p.property,← h,u.symm_apply_apply]⟩
    left_inv := fun p => Subtype.ext (shift_cancel u p.val)
    right_inv := fun p => Subtype.ext (shift_cancel u.symm p.val) }

theorem lift_sum (x : A ↪ X) (f : (A ↪ X) → R) :
    ∑ p : X ↪ X, f (x.trans p) = (repeatCount x : R) * ∑ z, f z := by
  rw [← Fintype.sum_fiberwise (fun p : X ↪ X => x.trans p) (fun p => f (x.trans p)),mul_sum]
  refine sum_congr rfl fun z _ => ?_
  have e (u : Lifts x z) : f (x.trans u.val) = f z := by rw [u.property]
  change (∑ u : Lifts x z, f (x.trans u.val)) = _
  simp only [e,sum_const,card_univ,nsmul_eq_mul,lifts]

theorem placed (h : Simple G) (x : G.L ↪ X) (y : G.R ↪ Y)
    (Z : X → Y → R) (u : X ↪ X) (v : Y ↪ Y) :
    filled (matrix G x y) Z u v =
      ∏ e, Z (x.trans u (G.left e)) (y.trans v (G.right e)) := by
  let g := fun e => (x (G.left e),y (G.right e))
  have inj : Function.Injective g := fun _ _ a => h
    (Prod.ext (x.injective (congrArg Prod.fst a)) (y.injective (congrArg Prod.snd a)))
  let f (z : X × Y) := if matrix G x y z.1 z.2 then Z (u z.1) (v z.2) else 1
  have e : (∏ p ∈ univ.image g, f p) = ∏ p, f p := by
    refine prod_subset (subset_univ _) fun z _ hz => ite_eq_right ?_
    intro a
    obtain ⟨i,l,r⟩ := of_decide_eq_true a
    exact hz (mem_image.mpr ⟨i,mem_univ _,Prod.ext l r⟩)
  rw [prod_image inj.injOn,Fintype.prod_prod_type] at e
  refine e.symm.trans (prod_congr rfl fun i _ => ite_eq_left ?_)
  exact decide_eq_true ⟨i,rfl,rfl⟩

theorem normalize (h : Simple G) (x : G.L ↪ X) (y : G.R ↪ Y) (Z : X → Y → R) :
    orbit (matrix G x y) (Function.uncurry Z) =
      (repeatCount x : R) * (repeatCount y : R) * evaluate G Z := by
  rw [full_injections]
  simp_rw [placed h]
  let f (i : G.L ↪ X) (j : G.R ↪ Y) := ∏ e, Z (i (G.left e)) (j (G.right e))
  have a (u : X ↪ X) := lift_sum y (f (x.trans u))
  change (∑ u : X ↪ X, ∑ v : Y ↪ Y, f (x.trans u) (y.trans v)) = _
  simp_rw [a]
  rw [← mul_sum,lift_sum x (fun i => ∑ j, f i j),← mul_assoc,
    mul_comm (repeatCount y : R) (repeatCount x : R)]
  rfl

end Padding

end TensorFrontier.Hom.Rectangular
