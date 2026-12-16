import PrimeBounds.Weighted
/-!
# Mixed coefficients

Apply partial derivatives in a fixed order, contracting the result with
directions in an extension field. The directions themselves are held fixed.
In particular we never divide by the factorial of a degree.
-/
noncomputable section
open scoped Classical BigOperators
open MvPolynomial
namespace PrimeBounds
namespace Circuit
variable {K I F : Type} [Field K] [Field F]

namespace Solve
open Circuit

variable {J : Type} [LinearOrder J] [Fintype I]
variable (φ : RF K I →+* F) (d : J → I → F)

def iterate : List J → RF K I → F
  | [], x => φ x
  | a :: l, x => ∑ i, d a i * iterate l (partialD i x)

def jet (s : Finset J) (x : RF K I) := iterate φ d (s.sort (· ≤ ·)) x

@[simp] theorem jet_empty (x : RF K I) : jet φ d ∅ x = φ x := by simp [jet,iterate]

theorem jet_insert {a : J} {s : Finset J} (h : ∀ b ∈ s, a < b) (x : RF K I) :
    jet φ d (insert a s) x = ∑ i, d a i * jet φ d s (partialD i x) := by
  have hn : a ∉ s := fun m => lt_irrefl _ (h _ m)
  simp only [jet,Finset.sort_insert _ (fun b m => (h b m).le) hn,iterate]

@[simp] theorem jet_single (a : J) (x : RF K I) :
    jet φ d {a} x = ∑ i, d a i * φ (partialD i x) := by
  simpa using jet_insert φ d (a:=a) (s:=∅) (by simp) x

@[simp] theorem jet_zero (s : Finset J) : jet φ d s 0 = 0 := by
  induction s using Finset.induction_on_min with
  | empty => simp
  | insert a s h ih => simp [jet_insert φ d h,partial_still zero_still,ih]

theorem jet_add (s : Finset J) (x y : RF K I) :
    jet φ d s (x+y) = jet φ d s x + jet φ d s y := by
  induction s using Finset.induction_on_min generalizing x y with
  | empty => simp
  | insert a s h ih =>
    simp only [jet_insert φ d h,partial_add,ih,mul_add,Finset.sum_add_distrib]

theorem jet_sum {A : Type} (s : Finset J) (u : Finset A) (f : A → RF K I) :
    jet φ d s (∑ a ∈ u, f a) = ∑ a ∈ u, jet φ d s (f a) := by
  induction u using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha,jet_add,ih,Finset.sum_insert ha]

theorem jet_mul (s : Finset J) (x y : RF K I) :
    jet φ d s (x*y) = ∑ t ∈ s.powerset, jet φ d t x * jet φ d (s \ t) y := by
  induction s using Finset.induction_on_min generalizing x y with
  | empty => simp
  | insert a s h ih =>
    have hn : a ∉ s := fun m => lt_irrefl _ (h _ m)
    simp only [jet_insert φ d h,partial_mul,jet_add,ih,mul_add,Finset.sum_add_distrib,
      Finset.sum_powerset_insert hn,Finset.mul_sum]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht' := Finset.mem_powerset.mp ht
      have he : a ∉ t := fun m => hn (ht' m)
      rw [Finset.insert_sdiff_of_notMem s he,jet_insert φ d
        (fun b m => h b (Finset.mem_sdiff.mp m).1),Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht' := Finset.mem_powerset.mp ht
      have he : insert a s \ insert a t = s \ t := by
        ext i
        by_cases e : i = a
        · simp [e,hn]
        · simp [e]
      rw [he,jet_insert φ d (fun b m => h b (ht' m)),Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring

theorem jet_still {s : Finset J} (hs : s.Nonempty) {x : RF K I} (hx : x ∈ still K I) :
    jet φ d s x = 0 := by
  induction s using Finset.induction_on_min with
  | empty => simp at hs
  | insert a s h ih => simp [jet_insert φ d h,partial_still hx]

theorem jet_linear {a : RF K I} (ha : a ∈ still K I) (s : Finset J) (x : RF K I) :
    jet φ d s (a*x) = φ a * jet φ d s x := by
  rw [jet_mul,Finset.sum_eq_single_of_mem ∅ (by simp)]
  · simp
  · intro t ht he
    rw [jet_still φ d (Finset.nonempty_iff_ne_empty.mpr he) ha,zero_mul]

@[simp] theorem jet_letter (a : J) (i : I) : jet φ d {a} (input K i) = d a i := by
  simp

theorem jet_input {s : Finset J} (hs : 2 ≤ s.card) (i : I) :
    jet φ d s (input K i) = 0 := by
  induction s using Finset.induction_on_min with
  | empty => simp at hs
  | insert a s h ih =>
    rw [jet_insert φ d h]
    have hp : s.Nonempty := Finset.card_pos.mp (by have := Finset.card_insert_le a s; omega)
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [partial_input]
    split <;> simp [jet_still φ d hp one_still]

end Solve
end Circuit
end PrimeBounds
