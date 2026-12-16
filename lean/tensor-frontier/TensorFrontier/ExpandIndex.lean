import TensorFrontier.GameWord
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.FinRange

/-!
# Row-major indexing of the expanded table
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity.Projection

variable {m n a b c : ℕ} {Z : Type}

theorem range_pair (f : Fin (m*n) → Z) :
    (List.finRange (m*n)).map f = (List.finRange m).flatMap
      (fun i => (List.finRange n).map fun j => f (finProdFinEquiv (i,j))) := by
  rw [← List.ofFn_eq_map,List.ofFn_mul,List.flatMap_def]
  simp only [List.ofFn_eq_map]
  congr 1
  apply List.map_congr_left
  intro i _
  apply List.map_congr_left
  intro j _
  congr 1
  apply Fin.ext
  simp [finProdFinEquiv,Nat.add_comm,Nat.mul_comm]

theorem flat_pair (f : Fin (m*n) → List Z) :
    (List.finRange (m*n)).flatMap f = (List.finRange m).flatMap
      (fun i => (List.finRange n).flatMap fun j => f (finProdFinEquiv (i,j))) := by
  rw [List.flatMap_def,range_pair]
  simp [List.flatMap_def,List.flatten_flatten,Function.comp_def]

def addresses (a b c : ℕ) : List (Address a b c) :=
  (List.finRange a).flatMap fun i => (List.finRange b).flatMap fun j =>
    (List.finRange c).map fun k => (i,j,k)

def idx (e : Fin n) (x : Address a b c) : Fin (n*a*b*c) :=
  finProdFinEquiv (finProdFinEquiv (finProdFinEquiv (e,x.1),x.2.1),x.2.2)

theorem split_idx (e : Fin n) (x : Address a b c) : splitIndex n a b c (idx e x) = (e,x) := by
  simp [idx,splitIndex,prodCongr_apply,prodAssoc_apply]

theorem addr_length (a b c : ℕ) : (addresses a b c).length = a*b*c := by
  simp [addresses,List.length_flatMap,Nat.mul_assoc]

end TensorFrontier.Cubic.Parity.Projection
