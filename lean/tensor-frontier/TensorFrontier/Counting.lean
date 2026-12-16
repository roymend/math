import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Rat.Defs
import Mathlib.Logic.Equiv.Basic

/-!
# Counting logic on rational matrices

Dawar, Pago, Seppelt (arXiv:2502.06740, Definition 5.1, pp. 28–29).
The two vertex sorts are disjoint, as in their definition of isomorphism.
Exact counting and threshold counting define each other by Boolean operations.
We use exact counting, indexed variables and finite syntax. All indices below
are variable names, not de Bruijn levels. Rebinding shadows an earlier name.
-/
noncomputable section
open Finset Function
open scoped Classical

namespace TensorFrontier.Counting

abbrev Table (n m : ℕ) := Fin n → Fin m → ℚ
abbrev Point (n m : ℕ) := Fin n ⊕ Fin m

/-- Formulas with at most `k` variable names, allowing free variables. -/
inductive Formula (k : ℕ) where
  | top
  | left (i : Fin k)
  | right (i : Fin k)
  | same (i j : Fin k)
  | edge (i j : Fin k) (q : ℚ)
  | and (a b : Formula k)
  | neg (a : Formula k)
  | count (i : Fin k) (r : ℕ) (a : Formula k)

variable {k n m : ℕ}

def Formula.free : Formula k → Finset (Fin k)
  | .top => ∅
  | .left i | .right i => {i}
  | .same i j | .edge i j _ => {i, j}
  | .and a b => a.free ∪ b.free
  | .neg a => a.free
  | .count i _ a => a.free.erase i

def weighted (X : Table n m) (q : ℚ) : Option (Point n m) → Option (Point n m) → Prop
  | some (.inl i), some (.inr j) => X i j = q
  | _, _ => False

abbrev Env (k n m : ℕ) := Fin k → Option (Point n m)

def Formula.eval (X : Table n m) : Formula k → Env k n m → Prop
  | .top, _ => True
  | .left i, e => ∃ a, e i = some (.inl a)
  | .right i, e => ∃ b, e i = some (.inr b)
  | .same i j, e => e i = e j
  | .edge i j q, e => weighted X q (e i) (e j)
  | .and a b, e => a.eval X e ∧ b.eval X e
  | .neg a, e => ¬ a.eval X e
  | .count i r a, e =>
    (∑ x : Fin n, if a.eval X (update e i (some (.inl x))) then 1 else 0) +
    (∑ y : Fin m, if a.eval X (update e i (some (.inr y))) then 1 else 0) = r

def Indist (k : ℕ) (X Y : Table n m) : Prop :=
  ∀ φ : Formula k, φ.free = ∅ → (φ.eval X (fun _ => none) ↔ φ.eval Y (fun _ => none))

def WidthLE (k : ℕ) (f : Table n m → ℚ) : Prop :=
  ∀ X Y, Indist k X Y → f X = f Y

def hist (X : Table n m) (i : Fin n) (q : ℚ) : ℕ :=
  ∑ j, if X i j = q then 1 else 0

/-- Test a finite list of expected multiplicities using a single bound variable. -/
def rowTest (h : ℚ → ℕ) : List ℚ → Formula 2
  | [] => .left 0
  | q :: qs => .and (.count 1 (h q) (.edge 0 1 q)) (rowTest h qs)

theorem rowTest_free (h : ℚ → ℕ) (qs : List ℚ) : (rowTest h qs).free = {0} := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp [rowTest, Formula.free, ih]; decide

theorem rowTest_left (X : Table n m) (i : Fin n) (h : ℚ → ℕ) (qs : List ℚ)
    (e : Env 2 n m) (he : e 0 = some (.inl i)) :
    (rowTest h qs).eval X e ↔ ∀ q ∈ qs, hist X i q = h q := by
  induction qs with
  | nil => simp [rowTest, Formula.eval, he]
  | cons q qs ih =>
    simp [rowTest, Formula.eval, ih, update_of_ne, he, weighted, hist]

theorem rowTest_right (X : Table n m) (i : Fin m) (h : ℚ → ℕ) (qs : List ℚ)
    (e : Env 2 n m) (he : e 0 = some (.inr i)) : ¬ (rowTest h qs).eval X e := by
  induction qs with
  | nil => simp [rowTest, Formula.eval, he]
  | cons q qs ih => simp [rowTest, Formula.eval, ih]

def occurrences {α β : Type} [Fintype α] [DecidableEq β] (f : α → β) (b : β) : ℕ :=
  ∑ x, if f x = b then 1 else 0

theorem rowSentence (X : Table n m) (h : ℚ → ℕ) (r : ℕ) (qs : List ℚ)
    (cover : ∀ i, (∀ q ∈ qs, hist X i q = h q) ↔ hist X i = h) :
    (Formula.count 0 r (rowTest h qs)).eval X (fun _ => none) ↔
    occurrences (hist X) h = r := by
  rw [Formula.eval]
  have left (i : Fin n) :
      (rowTest h qs).eval X (update (fun _ => none) 0 (some (.inl i))) ↔ hist X i = h :=
    (rowTest_left X i h qs _ (by simp)).trans (cover i)
  have right (j : Fin m) :
      ¬ (rowTest h qs).eval X (update (fun _ => none) 0 (some (.inr j))) :=
    rowTest_right X j h qs _ (by simp)
  simp [occurrences, left, right]

private theorem probes (X : Table n m) (h : ℚ → ℕ) :
    ∃ f : Fin n → ℚ, ∀ i, hist X i (f i) = h (f i) → hist X i = h := by
  have aux (i : Fin n) : ∃ q, hist X i q = h q → hist X i = h := by
    by_cases hi : hist X i = h
    · exact ⟨0, fun _ => hi⟩
    obtain ⟨q, hq⟩ := Function.ne_iff.mp hi
    exact ⟨q, fun h' => (hq h').elim⟩
  exact Classical.axiomOfChoice aux

/-- A distinguishing test never needs an infinite conjunction over rationals.
One witness of disagreement per row of either input suffices. -/
theorem hist_occurrences {X Y : Table n m} (he : Indist 2 X Y) (h : ℚ → ℕ) :
    occurrences (hist X) h = occurrences (hist Y) h := by
  obtain ⟨f, hf⟩ := probes X h
  obtain ⟨g, hg⟩ := probes Y h
  let qs := (univ.image f ∪ univ.image g).toList
  have hx (i : Fin n) : (∀ q ∈ qs, hist X i q = h q) ↔ hist X i = h :=
    ⟨fun a => hf i (a (f i) (by simp [qs])), fun a q _ => congrFun a q⟩
  have hy (i : Fin n) : (∀ q ∈ qs, hist Y i q = h q) ↔ hist Y i = h :=
    ⟨fun a => hg i (a (g i) (by simp [qs])), fun a q _ => congrFun a q⟩
  let r := occurrences (hist Y) h
  have same := he (.count 0 r (rowTest h qs)) (by simp [Formula.free, rowTest_free])
  exact (rowSentence X h r qs hx).mp (same.mpr ((rowSentence Y h r qs hy).mpr rfl))

theorem perm_of_occurrences {α β : Type} [Fintype α] [DecidableEq β] (f g : α → β)
    (he : ∀ b, occurrences f b = occurrences g b) :
    ∃ π : Equiv.Perm α, ∀ x, f x = g (π x) := by
  have hc (b : β) : Fintype.card {x // f x = b} = Fintype.card {x // g x = b} := by
    simpa only [Fintype.card_subtype, Finset.card_filter, occurrences] using he b
  let p (b : β) := Fintype.equivOfCardEq (hc b)
  refine ⟨(Equiv.sigmaFiberEquiv f).symm.trans
      ((Equiv.sigmaCongrRight p).trans (Equiv.sigmaFiberEquiv g)), fun x => ?_⟩
  exact (p (f x) ⟨x,rfl⟩).property.symm

/-- Two-variable equivalence identifies the matrix up to a single row
permutation and an independent column permutation for each row. -/
theorem perm_rows {X Y : Table n m} (he : Indist 2 X Y) :
    ∃ π : Equiv.Perm (Fin n), ∀ i, ∃ σ : Equiv.Perm (Fin m),
      ∀ j, X i j = Y (π i) (σ j) := by
  obtain ⟨π, hp⟩ := perm_of_occurrences _ _ (hist_occurrences he)
  refine ⟨π, fun i => perm_of_occurrences _ _ ?_⟩
  intro b
  simpa [hist, occurrences] using congrFun (hp i) b

end TensorFrontier.Counting
