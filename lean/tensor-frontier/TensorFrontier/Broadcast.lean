/- Adapted from OpenAI, openai/math, revision 231fff3d84657fd4e36282e32c099d048bbe6b68,
lean/OAI/LinearAlgebra/SpectralBooks/CopyLabelTensor.lean and CopyLabelOutput.lean.
Licensed under Apache-2.0. Generalized from a pair of marked indices to
an arbitrary nonempty set of marked indices. See THIRD_PARTY.md. -/
import OAI.LinearAlgebra.SpectralBooks.CopyLabelOneShot

/-!
# One new recipient for an arbitrary shared label

The old sites are indexed by an anchor and k other indices. A further
option type supplies the new site. Grouping permits repeated sites.
-/
noncomputable section
open OAI OAI.LinearAlgebra.SpectralBooks
open SiteTensor Finset
open scoped Classical BigOperators NNReal
namespace TensorFrontier.Broadcast

variable {I K : Type} [Fintype I] [Field K] {k q : ℕ}


abbrev Old (k : ℕ) := Option (Fin k)
abbrev All (k : ℕ) := Option (Old k)

def extend (σ : Old k → I) (z : I) : All k → I
  | none => z
  | some i => σ i

variable (T : Raw.{0} I K) (σ : Old k → I) (z : I) (u : T.Leg (σ none) → Fin q)

def output : Raw.{0} I K where
  Leg i := T.Leg i × ({j : All k // extend σ z j = i} → Fin q)
  finiteLeg _ := inferInstance
  coeff x := T.coeff (fun i => (x i).1) *
    (if (x z).2 ⟨none,rfl⟩ = u (x (σ none)).1 ∧
      ∀ j : Fin k, (x (σ (some j))).2 ⟨some (some j),rfl⟩ =
        (x (σ none)).2 ⟨some none,rfl⟩ then 1 else 0)

omit [Fintype I] in
private def splitLeg {D : Type} (i : I) :
    ({t : All k // extend σ z t = i} → D) ≃
      ({_u : Unit // z = i} → D) × ({r : Old k // σ r = i} → D) where
  toFun x := (fun v => x ⟨none, v.property⟩, fun r => x ⟨some r.val,r.property⟩)
  invFun y t := by
    rcases t with ⟨_|j,h⟩
    · exact y.1 ⟨(),h⟩
    · exact y.2 ⟨j,h⟩
  left_inv x := by
    funext t
    rcases t with ⟨_|j,h⟩ <;> rfl
  right_inv y := by
    apply Prod.ext
    · funext v; rfl
    · funext v; rfl

theorem factor :
    (output T σ z u).Equivalent
      ((T.appendLabel z (Fin q) (fun t => u (t (σ none)))).mul
        ((Raw.diagonal (Old k) K (Fin q)).group σ)) := by
  let e (i : I) := ((Equiv.refl (T.Leg i)).prodCongr (splitLeg (D := Fin q) σ z i)).trans
    (Equiv.prodAssoc _ _ _).symm
  apply Raw.reindex_equivalent e
  intro x
  let v (r : Old k) : Fin q := (e (σ r) (x _)).2 ⟨r,rfl⟩
  have hd : (Raw.diagonal (Old k) K (Fin q)).coeff v =
      if ∀ j, v (some j) = v none then 1 else 0 := by
    rw [Raw.diagonal_coeff_at none]
    simp [Option.forall]
  change _ = _ * (Raw.diagonal (Old k) K (Fin q)).coeff v
  rw [hd]
  change T.coeff (fun i => (x i).1) *
    (if (x z).2 ⟨none,rfl⟩ = u (x (σ none)).1 ∧
      ∀ j, v (some j) = v none then 1 else 0) =
    @ite K ((x z).2 ⟨none,rfl⟩ = u (x (σ none)).1) (Classical.propDecidable _)
      (T.coeff (fun i => (x i).1)) 0 *
      (if ∀ j, v (some j) = v none then 1 else 0)
  split_ifs <;> simp_all

end TensorFrontier.Broadcast
