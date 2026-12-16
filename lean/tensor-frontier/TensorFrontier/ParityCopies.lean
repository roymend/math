import TensorFrontier.ParityGame
import TensorFrontier.ParityObstruction

/-! # Permuting active copies and fixing unused positions -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj.Parity

variable {d k n m : ℕ} {p r : param}

abbrev Token (k : ℕ) (p : param) := copies (capacity (Name k) p)

def offset (D : Matrix k) : Token k p → Token k p
  | ⟨none,t⟩ => ⟨none,t⟩
  | ⟨some x,t⟩ => ⟨some (move D x),t⟩

theorem offset_twice (D : Matrix k) (x : Token k p) : offset D (offset D x) = x := by
  rcases x with ⟨_|x,t⟩
  · rfl
  · exact congrArg (fun b : Name k => (⟨some b,t⟩ : Token k p)) (move_twice D x)

variable (o : Fin k) (e : Token k p ↪ Fin n)

def hue : Token k p → Fin k
  | ⟨none,_⟩ => o
  | ⟨some x,_⟩ => x.1

theorem depends (D E : Matrix k) (x : Token k p) (h : D (hue o x) = E (hue o x)) :
    offset D x = offset E x := by
  rcases x with ⟨_|a,t⟩
  · rfl
  · have u : move D a = move E a := by
      change D a.1 = E a.1 at h
      simp [move,slide,h]
    exact congrArg (fun b : Name k => (⟨some b,t⟩ : Token k p)) u

def shift (D : Matrix k) (x : Fin n) :=
  if h : x ∈ Set.range e then e (offset D h.choose) else x

theorem shift_apply (D : Matrix k) (x : Token k p) :
    shift e D (e x) = e (offset D x) := by
  have h : e x ∈ Set.range e := ⟨x,rfl⟩
  simp only [shift,dite_eq_left h,e.injective h.choose_spec]

theorem shift_twice (D : Matrix k) (x : Fin n) : shift e D (shift e D x) = x := by
  by_cases h : x ∈ Set.range e
  · obtain ⟨t,rfl⟩ := h
    rw [shift_apply,shift_apply,offset_twice]
  · simp [shift,h]

def colors : Palette k n where
  shade i := if h : i ∈ Set.range e then hue o h.choose else o
  send D := ⟨shift e D,shift e D,shift_twice e D,shift_twice e D⟩
  depends D E x h := by
    change shift e D x = shift e E x
    by_cases v : x ∈ Set.range e
    · simp only [dite_eq_left v] at h
      simp only [shift,dite_eq_left v,depends o D E _ h]
    · simp [shift,v]

theorem shade_apply (x : Token k p) : (colors o e).shade (e x) = hue o x := by
  have h : e x ∈ Set.range e := ⟨x,rfl⟩
  simp only [colors,dite_eq_left h,e.injective h.choose_spec]

end TensorFrontier.Hom.Inj.Parity
