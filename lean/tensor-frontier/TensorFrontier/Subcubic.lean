import TensorFrontier.CubicNetwork

/-!
# From maximum degree three to regular degree three

Unused ports are fixed points. Every vertex has a used port, and
every used port joins different vertices. We double the vertices
and match each unused port to its twin in the other layer.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic

structure Subcubic (V : Type) where
  mate : Port V → Port V
  back : Function.Involutive mate
  proper : ∀ z, (mate z).1 = z.1 → mate z = z
  covered : ∀ v, ∃ i, (mate (v,i)).1 ≠ v

namespace Subcubic
variable {V : Type} (G : Subcubic V)

def dst (v : V) (i : Fin 3) := (G.mate (v,i)).1

def used (v : V) (i : Fin 3) : ℕ := if G.dst v i = v then 0 else 1

def put (v : V) (b : Bool) (i : Fin 3) : Port (V × Bool) :=
  let z := G.mate (v,i)
  ((z.1,if z.1 = v then !b else b),z.2)

def double : Network (V × Bool) where
  mate z := G.put z.1.1 z.1.2 z.2
  back := by
    rintro ⟨⟨v,b⟩,i⟩
    change G.put (G.put v b i).1.1 (G.put v b i).1.2 (G.put v b i).2 = _
    simp only [put,Prod.mk.eta,G.back (v,i)]
    by_cases h : (G.mate (v,i)).1 = v
    · simp [h]
    · simp [h,Ne.symm h]
  other := by
    rintro ⟨⟨v,b⟩,i⟩
    change (G.put v b i).1 ≠ (v,b)
    by_cases h : (G.mate (v,i)).1 = v
    · simp [put,h]
    · simp [put,h]

variable [Fintype V]

/-- The sum of the degrees, hence twice the number of edges. -/
def total := ∑ v, ∑ i, G.used v i

theorem total_lower : Fintype.card V ≤ G.total := by
  have h (v : V) : 1 ≤ ∑ i, G.used v i := by
    obtain ⟨i,hi⟩ := G.covered v
    have a := Finset.single_le_sum (f := G.used v) (fun _ _ => Nat.zero_le _) (mem_univ i)
    exact le_trans (by simp [used,dst,hi]) a
  simpa [total] using sum_le_sum (s := univ) (fun v _ => h v)

theorem total_upper : G.total ≤ 3 * Fintype.card V := by
  have h (v : V) (i : Fin 3) : G.used v i ≤ 1 := by unfold used;split <;> decide
  simpa [total,Nat.mul_comm] using sum_le_sum (s := univ)
    (fun v _ => sum_le_sum (s := univ) (fun i _ => h v i))

def value (c : V → Bool) : ℝ := (∑ v, ∑ i, cut c v (G.dst v i)) / 2

theorem maximum : ∃ c, ∀ a, G.value a ≤ G.value c := by
  obtain ⟨c,_,h⟩ := exists_max_image univ G.value univ_nonempty
  exact ⟨c,fun a => h a (mem_univ _)⟩

def best := G.maximum.choose
def maxCut := G.value G.best

theorem le_cut (c : V → Bool) : G.value c ≤ G.maxCut := G.maximum.choose_spec c

theorem cut_le : 2 * G.maxCut ≤ G.total := by
  have h (v : V) (i : Fin 3) : cut G.best v (G.dst v i) ≤ G.used v i := by
    by_cases e : G.dst v i = v
    · simp [cut,bit,used,e]
    · simp [cut,bit,used,e]
      split <;> norm_num
  have a := sum_le_sum (s := univ) (fun v _ => sum_le_sum (s := univ) (fun i _ => h v i))
  unfold maxCut value total
  push_cast
  linarith only [a]

end Subcubic
end TensorFrontier.Cubic
