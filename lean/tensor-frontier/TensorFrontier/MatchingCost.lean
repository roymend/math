import TensorFrontier.MatchingClique
import TensorFrontier.Components
import TensorFrontier.Transfer
import TensorFrontier.Dyadic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# The arithmetic cost of extracting a matching

Once the alphabet is large enough to cover the constants depending
on k, the exponent is independent of k. This order of quantifiers
allows us to choose k from a robust clique bound.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj


open OAI.Computability.VPVNP PolynomiallyBounded
open MvPolynomial Robust

variable {G : Pattern} {k q n m x z : ℕ} {F : Type} [Field F]

theorem homogeneous (c : F) (G : Pattern) (n m : ℕ) :
    (C c * poly G F n m).IsHomogeneous G.deg := by
  have h : (poly G F n m).IsHomogeneous G.deg := by
    unfold poly evaluate
    apply IsHomogeneous.sum
    intro a _
    apply IsHomogeneous.sum
    intro b _
    simpa [Pattern.deg] using IsHomogeneous.prod univ
      (fun i : G.E => X (a (G.left i), b (G.right i))) (fun _ => 1)
      (fun _ _ => isHomogeneous_X F _)
  simpa only [zero_add] using (isHomogeneous_C _ c).mul h

theorem slot_count (k q : ℕ) :
    Fintype.card (Variable k 2 q) = Fintype.card (Slot k 2) * q^2 := by
  rw [Fintype.card_sigma]
  have e (h : Slot k 2) : Fintype.card (Entry h q) = q^2 := by
    simp [Entry,h.property]
  simp [e]

def estimate (x q z : ℕ) :=
  Model.transferCost (2+3*Model.simBound (x*x) (Model.singleCost z x)) x
    (q*((x+1)*((x+1)*(q+1)*((x+1)*(q+1))))) (q*q^2)

theorem estimate_poly {u v : ℕ → ℕ} (h : PolynomiallyBounded u)
    (t : PolynomiallyBounded v) : PolynomiallyBounded (fun q => estimate (u q) q (v q)) := by
  have i := PolynomiallyBounded.id
  have r := h.add (const 1)
  have a := (const 2).add ((const 3).mul (Model.sim_poly (h.mul h) (Model.single_poly t h)))
  have b := i.mul (r.mul ((r.mul succ).mul (r.mul succ)))
  have c := Model.sim_poly (i.mul (i.pow 2)) (Model.single_poly a h)
  exact (const 2).add ((const 3).mul (b.mul ((r.mul (c.add (const 1))).add (const 2))))

def threshold (k : ℕ) :=
  max (Sq k) (max (Fintype.card (Slot k 2)) (Fintype.card (Finset (Pair k))))

theorem extract [NeZero q] [CharZero F] {c : F} (hc : c ≠ 0) (h : Matching G (Sq k))
    (l : G.l + Sq k * Fintype.card (Label k q) ≤ n)
    (r : G.r + Sq k * Fintype.card (Label k q) ≤ m)
    (t : threshold k ≤ q) (a : n+m ≤ x) (d : G.deg ≤ x) {s : ℕ} (sz : s ≤ z)
    (easy : Model.circuit.border G.deg s (C c * poly G F n m)) :
    ∃ w : Word k q → F, (∀ y, w y ≠ 0) ∧
      Model.circuit.border (Fintype.card (Slot k 2)) (estimate x q z) (Robust.polynomial 2 w) := by
  obtain ⟨w,live,red⟩ := matching_project h l r hc
  have hom := homogeneous c G n m
  have step := easy.homogeneous (fun _ ne => by rw [Finsupp.degree_eq_weight_one];exact hom ne) G.deg
  refine ⟨w,live,(step.transfer hom.totalDegree_le red _).mono ?_⟩
  simp only [threshold,max_le_iff] at t
  have nl : n ≤ x := by omega
  have mr : m ≤ x := by omega
  have gl : G.l ≤ x := by omega
  have gr : G.r ≤ x := by omega
  obtain ⟨i,j,u⟩ := t
  rw [slot_count,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  unfold estimate Model.transferCost Model.simBound Model.singleCost overhead cloneCost
  gcongr


end TensorFrontier.Hom.Inj
