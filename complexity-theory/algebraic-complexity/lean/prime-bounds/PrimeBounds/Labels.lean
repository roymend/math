import PrimeBounds.Preprocess
import PrimeBounds.Stopping
/-!
# One fixed bank of labels for the expansion of all paths
-/
noncomputable section
open scoped Classical BigOperators
open MvPolynomial
namespace PrimeBounds
namespace Circuit
variable {K I F : Type} [Field K] [Field F]

namespace Solve
open Circuit

variable {J L : Type} {d : ℕ}

variable [LinearOrder J] [Fintype I]
variable (φ : RF K I →+* F) (D : J → L → L → I → F)
variable [Fintype J] (W : Submodule F (Row J L → F))

variable {N : Type} [Fintype N] (y : N → L → F)
variable (C : Finset (Cut J)) (w : List (Operand (RF K I) N))

structure Stops : Prop where
  single : ∀ (P : Finset J) (i : J), Cut.single P i ∈ C →
    ∀ a v, (a,v) ∈ w → ∀ z : Row J L → F, Uses (front P) z →
      z * marked φ D {i} a * output φ D y (insert i P)ᶜ v ∈ W
  split : ∀ (P : Finset J), Cut.split P ∈ C →
    ∀ a v, (a,v) ∈ w → ∀ z : Row J L → F, Uses (front P) z →
      z * output φ D y Pᶜ v ∈ W

variable (G : Finset (RF K I × RF K I))

abbrev Labels := ↥G ⊕ ↥w.toFinset

def fixed₁ : Cut J → Labels w G → Row J L → F
  | .pair i _, .inl h => marked φ D {i} h.val.1
  | .single _ i, .inr h => marked φ D {i} h.val.1
  | .split _, .inr _ => 1
  | _, _ => 0

def fixed₂ : Cut J → Labels w G → Row J L → F
  | .pair _ j, .inl h => marked φ D {j} h.val.2
  | .single P i, .inr h => output φ D y (insert i P)ᶜ h.val.2
  | .split P, .inr h => output φ D y Pᶜ h.val.2
  | _, _ => 0

def groupSpace := charge C (fixed₁ φ D w G) (fixed₂ φ D y w G)

theorem fixed_uses {f : Row J L → F} (h : f ∈ groupSpace φ D y C w G) :
    Expansion (H:=Labels w G) C f := by
  refine expand C _ _ ?_ ?_ h
  · intro c _ l
    cases c <;> cases l <;> first | exact marked_single _ _ _ _ | exact Uses.const _ 1 | exact Uses.const _ 0
  · intro c _ l
    cases c <;> cases l <;> first | exact marked_single _ _ _ _ | exact output_uses _ _ _ _ _ | exact Uses.const _ 0

theorem stops : Stops φ D (groupSpace φ D y C w G) y C w := by
  constructor
  · intro P i hc a v hw z hz
    let l : Labels w G := .inr ⟨(a,v),List.mem_toFinset.mpr hw⟩
    exact atom C (fixed₁ φ D w G) (fixed₂ φ D y w G) hc l (z:=z) hz
  · intro P hc a v hw z hz
    let l : Labels w G := .inr ⟨(a,v),List.mem_toFinset.mpr hw⟩
    have ht := atom C (fixed₁ φ D w G) (fixed₂ φ D y w G) hc l (z:=z) hz
    change z * 1 * output φ D y Pᶜ v ∈ groupSpace φ D y C w G at ht
    rwa [mul_one] at ht

theorem prices (σ : J ≃ Fin d) (st : Strategy σ C) {U : Set (RF K I)}
    (r : Recipes (still K I) (start K I) U G) :
    ∀ x ∈ U, ∀ s, Pays φ D (groupSpace φ D y C w G) s x := by
  refine preprocess r ?_
  intro a b hg i j ne z hz
  let l : Labels w G := .inl ⟨(a,b),hg⟩
  exact atom C (fixed₁ φ D w G) (fixed₂ φ D y w G) (st.pairs i j ne) l (z:=z) hz

end Solve
end Circuit
end PrimeBounds
