import TensorFrontier.Label

/-! # One more mark is an appended label, up to local maps -/
noncomputable section
open OAI OAI.LinearAlgebra.SpectralBooks
open SiteTensor Finset
open scoped Classical BigOperators NNReal
namespace TensorFrontier.Broadcast

variable {I K : Type} [Fintype I] [Field K] {k q : ℕ}

open TensorFrontier.State

variable (T : (I → Fin q) → K) (a : I) (S : Finset I)

variable (z : I)

abbrev Extended (q : ℕ) (z i : I) := Label q × ({_u : Unit // z = i} → Fin q)

def newLabel (x : I → Label q) (i : I) : Extended q z i :=
  (x i,fun _ => (x a).1)

def appended : Raw.{0} I K :=
  (marked T a S).appendLabel z (Fin q) (fun x => (x a).1)

theorem append_coeff :
    (appended T a S z).coeff = pushCoeff (newLabel a z ∘ mark a S) T := by
  rw [← pushCoeff_comp]
  funext y
  let x (i : I) : Label q := (y i).1
  have tests : newLabel a z x = y ↔ (y z).2 ⟨(),rfl⟩ = (x a).1 := by
    constructor
    · intro h
      exact (congrArg (fun v : Extended q z z => v.2 ⟨(),rfl⟩) (congrFun h z)).symm
    · intro h
      funext i
      refine Prod.ext rfl ?_
      funext v
      rcases v with ⟨_,rfl⟩
      exact h.symm
  unfold pushCoeff
  rw [sum_eq_single_of_mem x (mem_univ _)]
  · change @ite K ((y z).2 ⟨(),rfl⟩ = (x a).1) (Classical.propDecidable _) ((marked T a S).coeff x) 0 = _
    rw [tests]
    split_ifs <;> rfl
  · intro v _ ne
    apply ite_eq_right
    exact fun h => ne (funext fun i => congrArg Prod.fst (congrFun h i))

def keepNew (i : I) (v : Extended q z i) : Label q :=
  (v.1.1,if h : z = i then v.2 ⟨(),h⟩ else v.1.2)

def makeOld (i : I) (v : Label q) : Extended q z i :=
  ((v.1,if z = i then v.1 else v.2),fun _ => v.2)

theorem append_class (hz : z ∉ S) :
    ofRaw (marked T a (insert z S)) = ofRaw (appended T a S z) := by
  apply ofRaw_eq_iff.mpr
  constructor
  · have h := pushCoeff_restricts (keepNew (q := q) z) (appended T a S z).coeff
    have f : (fun (x : ∀ i, Extended q z i) i => keepNew z i (x i)) ∘
        (newLabel a z ∘ mark a S) = mark a (insert z S) := by
      funext x i
      by_cases hi : z = i
      · subst i; simp [keepNew,newLabel,mark]
      · simp [keepNew,newLabel,mark,hi,Ne.symm hi]
    rw [append_coeff,pushCoeff_comp,f] at h
    unfold Raw.Restricts
    rw [append_coeff]
    exact h
  · have h := pushCoeff_restricts (makeOld (q := q) z) (marked T a (insert z S)).coeff
    have f : (fun (x : I → Label q) i => makeOld z i (x i)) ∘ mark a (insert z S) =
        newLabel a z ∘ mark a S := by
      funext x i
      apply Prod.ext
      · by_cases hi : z = i
        · subst i; simp [makeOld,newLabel,mark,hz]
        · simp [makeOld,newLabel,mark,hi,Ne.symm hi]
      · funext v
        rcases v with ⟨_,rfl⟩
        simp [makeOld,newLabel,mark]
    change Crossing.IsRestriction (pushCoeff _ (pushCoeff (mark a (insert z S)) T)) _ at h
    rw [pushCoeff_comp,f] at h
    unfold Raw.Restricts
    rw [append_coeff]
    exact h

end TensorFrontier.Broadcast
