import TensorFrontier.Label

/-! # A tensor with a visible block index is a semiring sum -/
noncomputable section
open OAI OAI.LinearAlgebra.SpectralBooks
open SiteTensor Finset
open scoped Classical BigOperators NNReal
namespace TensorFrontier.Broadcast

variable {I K : Type} [Fintype I] [Field K] {k q : ℕ}


variable {X J : Type} [Fintype X]
abbrev raw (p : (I → X) → K) : Raw.{0} I K := ⟨fun _ => X,inferInstance,p⟩

theorem separate (p r : (I → X) → K) (P : X → Prop)
    (left : ∀ x, p x ≠ 0 → ∀ i, P (x i)) (right : ∀ x, r x ≠ 0 → ∀ i, ¬ P (x i)) :
    ofRaw (raw (p+r)) = ofRaw (raw p) + ofRaw (raw r) := by
  let inl (x : I → X) := fun i => (Sum.inl (x i) : X ⊕ X)
  let inr (x : I → X) := fun i => (Sum.inr (x i) : X ⊕ X)
  let take (_ : I) (v : X) : X ⊕ X := if P v then Sum.inl v else Sum.inr v
  let f (x : I → X) := fun i => take i (x i)
  have a : pushCoeff f p = pushCoeff inl p :=
    push_on_support (fun x hx => funext fun i => ite_eq_left (left x hx i))
  have b : pushCoeff f r = pushCoeff inr r :=
    push_on_support (fun x hx => funext fun i => ite_eq_right (right x hx i))
  change ofRaw _ = ofRaw ((raw p).add (raw r))
  apply ofRaw_eq_iff.mpr
  constructor
  · let forget (_ : I) := Sum.elim (id : X → X) (id : X → X)
    let g (x : I → X ⊕ X) := fun i => forget i (x i)
    have h : Crossing.IsRestriction (pushCoeff g (pushCoeff inl p + pushCoeff inr r))
        (pushCoeff inl p + pushCoeff inr r) :=
      pushCoeff_restricts forget _
    rw [pushCoeff_add,push_left (g := g) (f := inl) (fun _ => rfl),
      push_left (g := g) (f := inr) (fun _ => rfl)] at h
    exact h
  · have h : Crossing.IsRestriction (pushCoeff f (p+r)) (p+r) := pushCoeff_restricts take _
    rw [pushCoeff_add,a,b] at h
    exact h

variable [Nonempty I]

theorem class_sum (p : J → (I → X) → K) (tag : X → J)
    (seen : ∀ j x, p j x ≠ 0 → ∀ i, tag (x i) = j) (A : Finset J) :
    ofRaw (raw (∑ j ∈ A, p j)) = ∑ j ∈ A, ofRaw (raw (p j)) := by
  induction A using Finset.induction_on with
  | empty =>
    rw [sum_empty,sum_empty]
    exact (ofRaw_eq_zero_iff _).mpr rfl
  | @insert j A no ih =>
    rw [sum_insert no,sum_insert no,← ih]
    apply separate _ _ (fun x => tag x = j) (seen j)
    intro x hx i eq
    apply hx
    rw [Finset.sum_apply]
    apply sum_eq_zero
    intro v hv
    by_contra ne
    exact no ((seen v x ne i).symm.trans eq ▸ hv)

open TensorFrontier.State

variable (T : (I → Fin q) → K) (a : I) (S : Finset I)


theorem finish :
    ofRaw (marked T a univ) = ∑ j : Fin q, ofRaw (array (slice T a j)) := by
  let p (j : Fin q) := pushCoeff (mark a univ) (slice T a j)
  have e : pushCoeff (mark a univ) T = ∑ j, p j := by
    funext y
    simp only [p,Finset.sum_apply,pushCoeff]
    rw [sum_comm (s := (univ : Finset (Fin q)))]
    apply sum_congr rfl
    intro x _
    by_cases h : mark a univ x = y <;> simp [h,slice]
  have seen (j x) (hx : p j x ≠ 0) (i : I) : (x i).2 = j := by
    obtain ⟨y,rfl,nz⟩ := push_hit (f := mark a univ) (p := slice T a j) hx
    have h : y a = j := by by_contra n; exact nz (by simp [slice,n])
    simp [mark,h]
  change ofRaw (raw (pushCoeff (mark a univ) T)) = _
  rw [e,class_sum p Prod.snd seen]
  apply sum_congr rfl
  intro j _
  let f (_ : I) : Fin q ↪ Label q := ⟨fun t => (t,j),fun _ _ h => congrArg Prod.fst h⟩
  have eq : p j = pushCoeff (fun x i => f i (x i)) (slice T a j) := by
    apply push_on_support
    intro x hx
    have h : x a = j := by by_contra n; exact hx (by simp [slice,n])
    funext i
    refine Prod.ext rfl ?_
    change (if i ∈ (univ : Finset I) then x a else x i) = j
    rw [ite_eq_left (mem_univ _),h]
  have h := equivalent_pushCoeff f (slice T a j)
  rw [← eq] at h
  exact ofRaw_eq_iff.mpr ⟨h.2,h.1⟩

end TensorFrontier.Broadcast
