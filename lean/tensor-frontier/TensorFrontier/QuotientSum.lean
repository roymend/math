import TensorFrontier.CollisionQuotient
import TensorFrontier.MatchingCover

/-!
# An explicit homomorphism expansion on the original host

No volume hypothesis is used. The list may be very long. This
expansion will bound gate orbits, independently of the separate
polynomial-size construction for ordinary formulas.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj.Merge

variable {A B U V R F : Type} [Fintype A] [Fintype B] [Fintype U] [Fintype V]
  [CommRing R] [Field F]

theorem expand (w : (A → U) → (B → V) → R) :
    (∑ x : A ↪ U, ∑ y : B ↪ V, w x y) =
      ∑ D : Tests A × Tests B, ((-1:R)^D.1.card * (-1:R)^D.2.card) *
        ∑ x : Classes D.1 → U, ∑ y : Classes D.2 → V, w (x ∘ proj D.1) (y ∘ proj D.2) := by
  rw [sieve (fun x => ∑ y : B ↪ V, w x y),Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => ?_
  simp_rw [fun x : Classes p → U => sieve (fun y => w (x ∘ proj p) y)]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [← mul_sum,mul_assoc]

variable (G : Pattern)

abbrev Ids := Tests G.L × Tests G.R

def compressed (D : Ids G) : Pattern where
  L := Classes D.1
  R := Classes D.2
  E := G.E
  left := proj D.1 ∘ G.left
  right := proj D.2 ∘ G.right
  left_surj := (onto _).comp G.left_surj
  right_surj := (onto _).comp G.right_surj

def sign (c : F) (D : Ids G) := c * ((-1:F)^D.1.card * (-1:F)^D.2.card)

open MvPolynomial

theorem expansion (c : F) (n : ℕ) :
    C c * poly G F n n = source (compressed G) (sign G c) n := by
  unfold poly evaluate
  rw [expand (fun x y => ∏ e, X (x (G.left e),y (G.right e)) :
    (G.L → Fin n) → (G.R → Fin n) → MvPolynomial (Fin n × Fin n) F),mul_sum]
  unfold source
  refine sum_congr rfl fun D _ => ?_
  rw [sign,map_mul,map_mul,map_pow,map_pow,map_neg,map_one,← mul_assoc]
  rfl

theorem pin_image (p : Cover.Pins G) (D : Ids G) :
    ∃ t : Cover.Pins (compressed G D), t.L.card ≤ p.L.card ∧ t.R.card ≤ p.R.card := by
  have hit (e : G.E) : proj D.1 (G.left e) ∈ p.L.image (proj D.1) ∨
      proj D.2 (G.right e) ∈ p.R.image (proj D.2) :=
    (p.hit e).imp (mem_image_of_mem _) (mem_image_of_mem _)
  exact ⟨⟨p.L.image (proj D.1),p.R.image (proj D.2),hit⟩,card_image_le,card_image_le⟩

end TensorFrontier.Hom.Inj.Merge
