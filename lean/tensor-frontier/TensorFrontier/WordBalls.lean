import TensorFrontier.CubicNetwork
import Mathlib.Data.Fintype.Perm

/-!
# Finite permutations that grow short words

These permutations will give a finite cubic bipartite graph with a
height function based at every vertex. Below the prescribed height,
at most one edge out of a vertex fails to increase height by one.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic

namespace Girth
variable {g : ℕ} {X V : Type}

abbrev Letter := Fin 3

namespace Words

def ball : ℕ → Finset (List Letter)
  | 0 => {[]}
  | n+1 => insert [] (univ.biUnion (fun i : Letter => (ball n).image (List.cons i)))

theorem in_ball (n : ℕ) (l : List Letter) : l ∈ ball n ↔ l.length ≤ n := by
  induction n generalizing l with
  | zero => simp [ball]
  | succ n ih => cases l <;> simp [ball, ih]

abbrev Word (g : ℕ) := {l : List Letter // l.length ≤ g}

instance : Fintype (Word g) := Fintype.ofFinset (ball g) (in_ball g)

def empty : Word g := ⟨[], Nat.zero_le g⟩

/-- Disjoint transpositions of the pairs (w, i :: w) in which w
does not start with i. Unmatched words stay fixed. -/
def toggle (g : ℕ) (i : Letter) (l : List Letter) : List Letter :=
  if l.head? = some i then
    if l.tail.head? = some i then l else l.tail
  else if l.length < g then i :: l else l

theorem stays (i : Letter) (l : List Letter) (h : l.length ≤ g) :
    (toggle g i l).length ≤ g := by
  unfold toggle
  split_ifs <;> first | exact h | (simp only [List.length_cons, List.length_tail]; omega)

theorem twice (i : Letter) (l : List Letter) (h : l.length ≤ g) :
    toggle g i (toggle g i l) = l := by
  by_cases p : l.head? = some i
  · cases l with
    | nil => contradiction
    | cons j l =>
      have e : j = i := Option.some.inj p
      subst j
      have lt : l.length < g := h
      by_cases q : l.head? = some i <;> simp [toggle,q,lt]
  · by_cases lt : l.length < g <;> simp [toggle,p,lt]

def switch (i : Letter) (w : Word g) : Word g :=
  ⟨toggle g i w.val,stays i _ w.property⟩

theorem twice_switch (i : Letter) : Function.Involutive (switch (g := g) i) :=
  fun w => Subtype.ext (twice i w.val w.property)

def turn (g : ℕ) (i : Letter) : Perm (Word g) :=
  ⟨switch i,switch i,twice_switch i,twice_switch i⟩

theorem pair (i : Letter) (w : Word g) : turn g i (turn g i w) = w :=
  twice_switch i w

theorem grow (i : Letter) (w : Word g)
    (lt : w.val.length < g) (diff : w.val.head? ≠ some i) :
    (turn g i w).val = i :: w.val := by
  change toggle g i w.val = _
  simp [toggle,diff,lt]

theorem first (pos : 0 < g) (i : Letter) : (turn g i empty).val = [i] :=
  grow i empty pos (by simp [empty])

end Words

end Girth

end TensorFrontier.Cubic
