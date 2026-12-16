/- Adapted from OpenAI, openai/math, revision 231fff3d84657fd4e36282e32c099d048bbe6b68,
lean/OAI/LinearAlgebra/SpectralBooks/CopyLabelDegeneration.lean.
Licensed under Apache-2.0. Generalized from a pair of marked indices to
an arbitrary nonempty set of marked indices. See THIRD_PARTY.md. -/
import TensorFrontier.Broadcast

/-!
# Applying the diagonal degeneration to arbitrary coefficients

Each retained coefficient of the old tensor multiplies a coordinate
of the increment degeneration. The controlled local maps work in
every characteristic over an infinite field.
-/
noncomputable section
open OAI OAI.LinearAlgebra.SpectralBooks
open SiteTensor Finset
open scoped Classical BigOperators NNReal
namespace TensorFrontier.Broadcast

variable {I K : Type} [Fintype I] [Field K] {k q : ℕ}

variable (T : Raw.{0} I K) (σ : Old k → I) (z : I) (u : ∀ r, T.Leg (σ r) → Fin q)
  (agree : ∀ r x, T.coeff x ≠ 0 → u r (x (σ r)) = u none (x (σ none)))

variable [Infinite K]

def width (k q : ℕ) := 2*(k+1)*(q-1)+1

include agree in
theorem closure :
    (output T σ z (u none)).coeff ∈ affineZariskiClosure
      {S | Crossing.IsRestriction S
        (T.mul ((Raw.diagonal (All k) K (Fin (width k q))).group (extend σ z))).coeff} := by
  let Y := output T σ z (u none)
  let old (y : ∀ i, Y.Leg i) (i : I) := (y i).1
  let aux (y : ∀ i, Y.Leg i) (r : All k) := (y (extend σ z r)).2 ⟨r,rfl⟩
  let read (y : ∀ i, Y.Leg i) : IncrementCoordinate q k 0 :=
    ⟨u none (old y (σ none)), aux y (some none), aux y none,
      fun j => u (some j) (old y (σ (some j))),
      fun j => aux y (some (some j)), Fin.elim0⟩
  let pol (y : ∀ i, Y.Leg i) : MvPolynomial (IncrementCoordinate q k 0) K :=
    MvPolynomial.C (T.coeff (old y)) * MvPolynomial.X (read y)
  have eval (Z : IncrementCoordinate q k 0 → K) (y : ∀ i, Y.Leg i) :
      MvPolynomial.eval Z (pol y) = T.coeff (old y) * Z (read y) := by simp [pol]
  have shared (y : ∀ i, Y.Leg i) (hy : T.coeff (old y) ≠ 0) : (read y).shared :=
    ⟨fun j => agree (some j) (old y) hy, fun j => j.elim0⟩
  have target : (output T σ z (u none)).coeff =
      fun y => MvPolynomial.eval (commonLabelTarget K) (pol y) := by
    funext y
    rw [eval]
    change T.coeff (old y) * (if (read y).g = (read y).h ∧
      ∀ j, (read y).v j = (read y).a then 1 else 0) = T.coeff (old y) * _
    by_cases hy : T.coeff (old y) = 0
    · simp [hy]
    · simp only [commonLabelTarget, shared y hy, true_and]
  rw [target]
  apply mapsTo_affineZariskiClosure_of_polynomial pol _ (commonLabelTarget_mem_closure K q k 0)
  rintro Z ⟨U,V,G,hZ⟩
  let M : (r : All k) → T.Leg (extend σ z r) → Fin q → Fin (width k q) → K
    | none, _ => G
    | some none, t => U (u none t)
    | some (some j), t => V j (u (some j) t)
  have h := Raw.restrict_controlled_diagonal (extend σ z) T (fun _ => Fin q) (width k q) M
  change Crossing.IsRestriction _ _
  suffices he : (fun y => MvPolynomial.eval Z (pol y)) =
      (Raw.controlledDiagonal (extend σ z) T (fun _ => Fin q) (width k q) M).coeff by
    obtain ⟨N,hN⟩ := h
    exact ⟨N,fun y => (congrFun he y).trans (hN y)⟩
  funext y
  rw [eval,hZ]
  by_cases hy : T.coeff (old y) = 0
  · change T.coeff (old y) * _ = T.coeff (old y) * _
    simp [hy]
  · simp only [shared y hy, ↓reduceIte]
    apply congrArg (T.coeff (old y) * ·)
    apply Finset.sum_congr rfl
    intro l _
    rw [Fintype.prod_option,Fintype.prod_option,mul_comm _ (G _ l)]
    rfl

end TensorFrontier.Broadcast
