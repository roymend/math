import TensorFrontier.InsertValue
import TensorFrontier.SplitValue
import TensorFrontier.Build

/-! # Arithmetic cost of one table entry -/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom
namespace Pattern
variable {P : Pattern}

variable {A B U W : Finset P.V} {k : ℕ} {x y v : P.V} {m : Model}

open MvPolynomial
variable {n : ℕ} (K : Type) [Field K]

abbrev RingOf (n : ℕ) (K : Type) [Field K] := MvPolynomial (Fin n × Fin n) K

variable {K} {H : Set (RingOf n K)} {s : ℕ}

theorem append_edges (L : Finset P.E) (f : P.V → Fin n) {p : RingOf n K}
    (h : Build m H s p) : Build m H (s + L.card) (p * mon K f L) := by
  induction L using Finset.induction_on with
  | empty => simpa [mon] using h
  | @insert e L no ih =>
    rw [mon,prod_insert no,mul_comm (X _),← mul_assoc,card_insert_of_notMem no,← add_assoc]
    exact ih.var _

theorem compute_root (x : P.V) (U : Finset P.V) (no : x ∉ U)
    (h : ∀ f, Build m H s (value K U f)) (f : P.V → Fin n) :
    Build m H (n*(s+P.deg+1)) (value K (insert x U) f) := by
  rw [value_insert K no]
  have bound : (newEdges x U).card ≤ P.deg := card_le_univ _
  have each (i : Fin n) := (append_edges (newEdges x U) (Function.update f x i)
    (h (Function.update f x i))).relax (Nat.add_le_add_left bound s)
  simpa using Build.sum univ _ (fun i _ => each i)

theorem compute_parts (ok : m ≠ .abp) (cut : Apart A B) {t : ℕ}
    (l : ∀ f, Build m H s (value K A f)) (r : ∀ f, Build m H t (value K B f))
    (f : P.V → Fin n) :
    Build m H (s+t+1) (value K (A ∪ B) f) := by
  rw [value_split _ cut]
  exact Build.mul ok (l _) (r _)

end Pattern
end TensorFrontier.Hom
