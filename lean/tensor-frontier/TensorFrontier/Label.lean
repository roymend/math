import TensorFrontier.BroadcastPrice
import TensorFrontier.Copy
import OAI.LinearAlgebra.SpectralBooks.SiteTensor.Push

/-! # Recording a common coordinate at a subset of the sites -/
noncomputable section
open OAI OAI.LinearAlgebra.SpectralBooks
open SiteTensor Finset
open scoped Classical BigOperators NNReal
namespace TensorFrontier.Broadcast

variable {I K : Type} [Fintype I] [Field K] {k q : ℕ}


section Push
variable {A B : Type} [Fintype A] {f g : A → B} {p : A → K}

theorem push_on_support (h : ∀ x, p x ≠ 0 → f x = g x) :
    pushCoeff f p = pushCoeff g p := by
  funext y
  apply Finset.sum_congr rfl
  intro x _
  by_cases ne : p x = 0
  · simp [ne]
  · rw [h x ne]

theorem push_hit {y : B} (hy : pushCoeff f p y ≠ 0) :
    ∃ x, f x = y ∧ p x ≠ 0 := by
  by_contra! h
  apply hy
  exact sum_eq_zero fun x _ => by split <;> first | rfl | exact h _ (by assumption)

theorem push_self (p : A → K) : pushCoeff id p = p := by
  funext x
  simp [pushCoeff]

theorem push_left [Fintype B] {g : B → A} (h : Function.LeftInverse g f) :
    pushCoeff g (pushCoeff f p) = p := by
  rw [pushCoeff_comp, h.id, push_self]

end Push

open TensorFrontier.State

variable (T : (I → Fin q) → K) (a : I) (S : Finset I)

abbrev Label (q : ℕ) := Fin q × Fin q

def mark (x : I → Fin q) (i : I) : Label q := (x i,if i ∈ S then x a else x i)

def marked : Raw.{0} I K where
  Leg _ := Label q
  finiteLeg _ := inferInstance
  coeff := pushCoeff (mark a S) T

theorem marked_ne (ht : T ≠ 0) : (marked T a S).coeff ≠ 0 := by
  intro h
  have e := push_left (p := T) (f := mark a S) (g := fun x i => (x i).1) (fun _ => rfl)
  change pushCoeff (mark a S) T = 0 at h
  rw [h] at e
  exact ht (by rw [← e]; ext; simp [pushCoeff])

theorem visible {i : I} (hi : i ∈ S) (x : ∀ i, (marked T a S).Leg i)
    (hx : (marked T a S).coeff x ≠ 0) : (x i).2 = (x a).1 := by
  obtain ⟨y,rfl,_⟩ := push_hit (f := mark a S) (p := T) hx
  exact ite_eq_left hi

theorem start (b : I) (agree : ∀ x, T x ≠ 0 → x a = x b) :
    ofRaw (marked T a {a,b}) = ofRaw (array T) := by
  let f (_ : I) : Fin q ↪ Label q := ⟨fun j => (j,j),fun _ _ h => congrArg Prod.fst h⟩
  have eq : pushCoeff (mark a {a,b}) T = pushCoeff (fun x i => f i (x i)) T := by
    apply push_on_support
    intro x hx
    funext i
    refine Prod.ext rfl ?_
    change (if i ∈ ({a,b} : Finset I) then x a else x i) = x i
    split
    · next h =>
        simp only [mem_insert,mem_singleton] at h
        rcases h with rfl | rfl
        · rfl
        · exact agree _ hx
    · rfl
  have h := equivalent_pushCoeff f T
  rw [← eq] at h
  exact ofRaw_eq_iff.mpr ⟨h.2,h.1⟩

end TensorFrontier.Broadcast
