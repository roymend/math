import TensorFrontier.Arms

/-!
# Shortest arms at a subcubic junction

Minimize the sum of distances to the at most three attachment vertices,
counted with multiplicity. If two arms meet away from the minimizer,
moving to their meeting point shortens both. At most one remaining
arm needs to get longer.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom
namespace Pattern
variable {P : Pattern}

variable {I : Type} {A : Finset P.V} {x v : P.V} {J : Finset I} {d : I → P.V}

def Center (A : Finset P.V) (J : Finset I) (d : I → P.V) (x : P.V) :=
  x ∈ A ∧ ∀ v ∈ A, ∑ p ∈ J, distance A x (d p) ≤ ∑ p ∈ J, distance A v (d p)

theorem center_exists (h : A.Nonempty) (J : Finset I) (d : I → P.V) :
    ∃ x, Center A J d x :=
  A.exists_min_image (fun x => ∑ p ∈ J, distance A x (d p)) h

theorem Center.meet (h : Center A J d x) (conn : Connected A)
    (hd : ∀ p ∈ J, d p ∈ A) (hj : J.card ≤ 3)
    {p q : I} (hp : p ∈ J) (hq : q ∈ J) (ne : p ≠ q)
    {L M : Finset P.E} (l : Arm A x (d p) L) (r : Arm A x (d q) M)
    (pl : 0 < load L (d p) v) (pr : 0 < load M (d q) v) : x = v := by
  by_contra hv
  have hx := (l.path _ pl).1
  have pos := hx.positive hv
  have left := (l.path _ pl).2.2
  have right := (r.path _ pr).2.2
  have hq' := mem_erase.mpr ⟨ne.symm,hq⟩
  let T := (J.erase p).erase q
  have size : T.card ≤ 1 := by
    unfold T
    rw [card_erase_of_mem hq',card_erase_of_mem hp]
    omega
  have rest : ∑ i ∈ T, distance A v (d i) ≤
      distance A x v + ∑ i ∈ T, distance A x (d i) := by
    calc
      _ ≤ ∑ i ∈ T, (distance A x v + distance A x (d i)) := by
        apply sum_le_sum
        intro i hi
        exact hx.triangle (conn _ h.1 _ (hd _ (mem_of_mem_erase (mem_of_mem_erase hi))))
      _ ≤ _ := by
        rw [sum_add_distrib,sum_const,smul_eq_mul]
        exact Nat.add_le_add_right ((Nat.mul_le_mul_right _ size).trans_eq (one_mul _)) _
  have opt := h.2 v (l.inside pl)
  rw [← add_sum_erase J _ hp,← add_sum_erase J _ hp,
    ← add_sum_erase _ _ hq',← add_sum_erase _ _ hq'] at opt
  dsimp only [T] at rest
  omega

end Pattern
end TensorFrontier.Hom
