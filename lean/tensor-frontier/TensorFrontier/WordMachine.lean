import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Basic

/-!
# Polynomial-time word maps and hardness of promise problems

A deterministic machine has two stacks, initialized with the input
on the right. One step inspects and removes their top symbols if
present, pushes two words and emits a word. A transition table is
finite, so the lengths pushed and emitted in a step are bounded by
a machine constant. The left and right stacks can hold the two
halves of a Turing tape.

For the letterwise reductions we just change the output field of
the transition table, preserving the number of steps. WordReduction
proves closure under a further polynomial-time computation on the
promise, as needed to expand a plain Label Cover table.
-/
noncomputable section
open Finset Equiv
open scoped Classical
namespace TensorFrontier.Cubic.Hardness

variable {A B C : Type}

structure Machine (A B : Type) where
  State : Type
  [states : Fintype State]
  Cell : Type
  [cells : Fintype Cell]
  start : State
  read : A → Cell
  transition : State → Option Cell → Option Cell →
    Option (State × List Cell × List Cell × List B)

attribute [instance] Machine.states Machine.cells

namespace Machine
variable (M : Machine A B)

/-- The fuel counts the final transition to the stopped state. -/
def run : ℕ → M.State → List M.Cell → List M.Cell → Option (List B)
  | 0, _, _, _ => none
  | t+1, q, l, r =>
    match M.transition q l.head? r.head? with
    | none => some []
    | some (p,u,v,w) =>
      (run t p (u ++ l.tail) (v ++ r.tail)).map (w ++ ·)

def eval (t : ℕ) (x : List A) := M.run t M.start [] (x.map M.read)

abbrev rename (f : B → C) : Machine A C where
  State := M.State
  Cell := M.Cell
  start := M.start
  read := M.read
  transition q l r := (M.transition q l r).map fun (p,u,v,w) => (p,u,v,w.map f)

theorem run_rename (f : B → C) (t : ℕ) (q : M.State) (l r : List M.Cell) :
    (M.rename f).run t q l r = (M.run t q l r).map (List.map f) := by
  induction t generalizing q l r with
  | zero => rfl
  | succ t ih =>
    simp only [run]
    rcases M.transition q l.head? r.head? with _|⟨p,u,v,w⟩
    · rfl
    simp only [Option.map_some, ih]
    cases M.run t p (u ++ l.tail) (v ++ r.tail) <;> simp

theorem eval_rename (f : B → C) (t : ℕ) (x : List A) :
    (M.rename f).eval t x = (M.eval t x).map (List.map f) :=
  M.run_rename f t _ _ _

end Machine

def timeBound (k d n : ℕ) := k * (n+1)^d

def Poly [Finite A] [Finite B] (f : List A → List B) :=
  ∃ (M : Machine A B) (k d : ℕ), ∀ x, M.eval (timeBound k d x.length) x = some (f x)

theorem Poly.rename [Finite A] [Finite B] [Finite C] {f : List A → List B} (hf : Poly f) (s : B → C) :
    Poly (fun x => (f x).map s) := by
  obtain ⟨M,k,d,h⟩ := hf
  exact ⟨M.rename s,k,d,fun x => by rw [Machine.eval_rename,h];rfl⟩

abbrev Binary := List Bool

def pair (x w : Binary) : List (Option Bool) := x.map some ++ none :: w.map some

/-- Polynomial-time verification with a polynomially bounded
binary certificate. The delimiter separates input and witness. -/
def InNP (L : Set Binary) :=
  ∃ (check : List (Option Bool) → Binary) (k d : ℕ), Poly check ∧
    ∀ x, x ∈ L ↔ ∃ w : Binary, w.length ≤ timeBound k d x.length ∧
      check (pair x w) = [true]

abbrev Problem (A : Type) := List A → Bool → Prop

def DisjointAnswers (p : Problem A) :=
  ∀ w b c, p w b → p w c → b = c

def Reduces [Finite A] (L : Set Binary) (p : Problem A) :=
  ∃ f : Binary → List A, Poly f ∧ ∀ x, p (f x) (decide (x ∈ L))

def NPHard [Finite A] (p : Problem A) := ∀ L, InNP L → Reduces L p

/-- A reduction that acts independently and uniformly on each
letter of the source instance preserves NP-hardness. -/
theorem NPHard.map [Finite A] [Finite B] {p : Problem A} {q : Problem B} (h : NPHard p) (s : A → B)
    (tr : ∀ w b, p w b → q (w.map s) b) : NPHard q := by
  intro L np
  obtain ⟨f,hf,e⟩ := h L np
  exact ⟨_,hf.rename s,fun x => tr _ _ (e x)⟩

end TensorFrontier.Cubic.Hardness
