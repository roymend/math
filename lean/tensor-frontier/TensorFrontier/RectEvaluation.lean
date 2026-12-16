import TensorFrontier.BagStability
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic

/-!
# Moving and evaluating rectangular circuits

Even if the extension of an input permutation is not unique, all
extensions induce the same permutation on the evaluation data.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Rectangular

open MvPolynomial
variable {n m : ℕ} {F : Type} [Field F] [CharZero F]

def read (F : Type) [Field F] [CharZero F] (X : Counting.Table n m) :=
  MvPolynomial.eval (fun a : Fin n × Fin m => (X a.1 a.2 : F))

namespace Circuit
variable (D : Circuit F (Fin n) (Fin m))

def value (g : D.G) : Value n m F := fun X => read F X (D.val g)

def kids (g : D.G) := (D.children g).map D.value

theorem atom {g : D.G} {i} (h : D.op g = .inl i) :
    D.value g = fun X => read F X (leaf i) := by
  funext X
  rw [value,D.computes,h]
  rfl

theorem internal {g : D.G} {b} (h : D.op g = .inr b) :
    D.value g = merge b (D.kids g) := by
  funext X
  rw [value,D.computes,h]
  simp only [combine,Sum.elim_inr,merge,kids,join,Multiset.map_map]
  cases b <;> simp only [Bool.false_eq_true,↓reduceIte,map_multiset_sum,map_multiset_prod,
    Multiset.map_map] <;> rfl

variable {D} {p : Moves n m} {e : Equiv.Perm D.G}

theorem value_move (h : D.Extends p e) (g : D.G) :
    D.value (e g) = move p (D.value g) := by
  induction g using D.induction with
  | step g ih =>
    have op := h.2.1 g
    cases a : D.op g with
    | inl i =>
      rw [a] at op
      rw [D.atom a,D.atom (show D.op (e g) = .inl (change p i) from op)]
      funext X
      cases i <;> simp [move,atMove,read,leaf,change]
    | inr b =>
      rw [a] at op
      rw [D.internal a,D.internal (show D.op (e g) = .inr b from op)]
      have s : D.kids (e g) = (D.kids g).map (move p) := by
        rw [kids,kids,h.2.2 g,Multiset.map_map,Multiset.map_map]
        exact Multiset.map_congr rfl ih
      rw [s]
      funext X
      rw [merge,Multiset.map_map]
      rfl

theorem kids_move (h : D.Extends p e) (g : D.G) :
    D.kids (e g) = (D.kids g).map (move p) := by
  rw [kids,kids,h.2.2 g,Multiset.map_map,Multiset.map_map]
  exact Multiset.map_congr rfl (fun i _ => value_move h i)

theorem suborbit {k : ℕ} {α Z X Y : Type} [Fintype X] [Fintype Y] (A : Sym.Action k α) (p : Sym.Γ k → Rearrange X Y)
    (t : Rearrange X Y → Z) (u : Z → α) (x : α)
    (eq : ∀ π, u (t (p π)) = A.move π x) :
    (A.orbit ∅ x).card ≤ (univ.image t).card := by
  suffices (A.orbit ∅ x) ⊆ (univ.image t).image u from
    (card_le_card this).trans card_image_le
  intro v hv
  obtain ⟨π,_,rfl⟩ := Sym.Action.mem_orbit.mp hv
  exact mem_image.mpr ⟨_,mem_image_of_mem t (mem_univ (p π)),eq π⟩

set_option maxHeartbeats 550000 in
theorem Orbits.restrict {s : ℕ} (h : D.Orbits s) (g : D.G) {k : ℕ}
    (A : Sym.Action k (Value n m F)) (p : Sym.Γ k → Moves n m)
    (eq : ∀ π, A.move π = move (p π)) :
    (A.bag.orbit ∅ (D.kids g)).card ≤ s := by
  obtain ⟨lift,w,t⟩ := h
  refine (suborbit A.bag p (fun q => lift q g) D.kids (D.kids g) ?_).trans (t g)
  intro π
  rw [kids_move (w (p π)),← eq]
  rfl

end Circuit

end TensorFrontier.Hom.Rectangular
