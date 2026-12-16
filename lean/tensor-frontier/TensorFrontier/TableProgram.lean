import TensorFrontier.WriteHeader

/-!
# The expansion is a linear-time two-stack computation

The constant depends on the fixed list of local addresses.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Hardness.Tabulate

variable {E S Z : Type} [Fintype E]
    (a d : ℕ) (tags : List S) (field : S → E → List Z)

def materialize (n : ℕ) (s : Binary) (x : List (List E)) : List (Output Z) :=
  List.replicate (n * tags.length) (.inl none) ++ number true (write (Fin.last a) s) ++
    number false (bits d) ++ x.flatMap (outputRow tags field)

theorem linear (pos : tags ≠ []) (n : ℕ) (s : Binary) (x : List (List E)) :
    ∃ t ≤ timeBound (2*tags.length+2) 1 (plain n s x).length,
      (machine a d tags field).eval t (plain n s x) =
        some (materialize a d tags field n s x) := by
  let k := 1+(x.flatMap line).length*(2*tags.length)
  refine ⟨k+1+s.length+n,?_,?_⟩
  · simp only [k,timeBound,pow_one,plain,List.length_append,List.length_map,
      List.length_replicate,List.length_singleton,Nat.add_mul]
    rw [Nat.mul_comm (x.flatMap line).length]
    have h := Nat.mul_le_mul_left (2*tags.length)
      (show (x.flatMap line).length ≤ n+s.length+1+(x.flatMap line).length+1 by omega)
    omega
  · have input : (plain n s x).map (machine a d tags field).read = plain n s x :=
      List.map_id _
    rw [Machine.eval,input]
    change execute a d tags field (k+1+s.length+n) (.header (Fin.last a)) [] (plain n s x) = _
    rw [plain, List.append_assoc,List.append_assoc,unary]
    simp only [List.cons_append,List.nil_append]
    rw [binary, table _ _ _ _ pos]
    simp [materialize]

end TensorFrontier.Cubic.Hardness.Tabulate
