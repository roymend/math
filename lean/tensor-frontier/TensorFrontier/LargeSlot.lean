import TensorFrontier.Decode

/-!
# When one slot sees many independent letters

The lower bound follows already from counting distinct active
variables in this slot. The argument applies to the degree border.
-/
noncomputable section
open Finset MvPolynomial OAI OAI.Hierarchy OAI.Computability.VPVNP
open OAI.Computability.BorderVNP ABPFirstCut
open scoped Classical BigOperators
namespace TensorFrontier.Robust

variable {k q n s t d r c L W Q : ℕ} {F K I H σ : Type} [Field F] [Field K]

open Placement

def Budget (r s : ℕ) (w : Word k q → K) :=
  coeffVector (Fintype.card (Slot k r)) (polynomial r w) ∈ degreeModelClosure
    (fun u f => circuitSize f ≤ u) (Fintype.card (Slot k r)) s

theorem input_bound {J : Type} [Fintype J] {v : I → Fin k}
    {w : Word k q → K} {read : I → Fin q → Fin t}
    (hr : 2 ≤ r) (hk : r ≤ k) (ht : 0 < t)
    (dec : Decodes (support w) v read) (small : Budget r s w)
    (h : Slot k r) (R : J ↪ I) (locality : ∀ j, v (R j) ∈ h.val) :
    t^Fintype.card J ≤ 2*s+1 := by
  have hits (y : J → Fin t) : ∃ x ∈ support w, ∀ j, read (R j) (x (v (R j))) = y j := by
    obtain ⟨x,hx,hits⟩ := dec (Function.extend R y (fun _ => ⟨0,ht⟩))
    exact ⟨x,hx,fun j => (hits (R j)).trans (R.injective.extend_apply ..)⟩
  choose x live hit using hits
  let labels : (J → Fin t) ↪ Variable k r q :=
    ⟨fun y => ⟨h,restrictTo (x y) h⟩,by
      intro y z e
      have agree : restrictTo (x y) h = restrictTo (x z) h := by simpa using e
      funext j
      rw [← hit y j,← hit z j]
      exact congrArg (read (R j)) (congrFun agree ⟨v (R j),locality j⟩)⟩
  have bound := Inputs.border_bound labels (fun y => index r (x y))
    (fun y => at_slot _ _) _ (fun y => by
      rw [read_coeff hr hk];exact (supported ..).mp (live y)) small
  simpa [Fintype.card_fun] using bound

variable {a : Fin k → ℕ}

abbrev Local (a : Fin k → ℕ) (c : ℕ) (u : Block k r) :=
  {z : Atom a // region r a z = u} × Atom a × Fin c × Bool

def inBlock (a : Fin k → ℕ) (c : ℕ) (u : Block k r) :
    Local a c u ↪ Ends (Atom a) c where
  toFun j := facing.symm (j.1.val,j.2)
  inj' := by
    intro x y e
    have eq := Prod.mk.inj (facing.symm.injective e)
    exact Prod.ext (Subtype.ext eq.1) eq.2

theorem large_slot {w : Word k q → K} {read : Ends (Atom a) c → Fin q → Fin t}
    (hr : 2 ≤ r) (hk : r ≤ k) (ht : 0 < t) (dec : Decodes (support w) vertex read)
    (small : Budget r s w) (u : Block k r) :
    t^(2*c*Fintype.card (Atom a)*countAt (region r a) u) ≤ 2*s+1 := by
  have mem (j : Local a c u) : vertex (inBlock a c u j) ∈ (Block.table hk u).val := by
    have h := Block.assigned (by omega : 0 < r) hk j.1.val.1
    change j.1.val.1 ∈ (Block.table hk (region r a j.1.val)).val at h
    rw [j.1.property] at h
    change (facing (facing.symm (j.1.val,j.2))).1.1 ∈ _
    rw [Equiv.apply_symm_apply]
    exact h
  have card : Fintype.card (Local a c u) =
      2*c*Fintype.card (Atom a)*countAt (region r a) u := by
    simp only [Local,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
      Fintype.card_subtype,countAt]
    ring
  rw [← card]
  exact input_bound hr hk ht dec small _ _ mem


end TensorFrontier.Robust
