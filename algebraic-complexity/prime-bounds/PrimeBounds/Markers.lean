import PrimeBounds.LinearJet
import PrimeBounds.Masks
import PrimeBounds.Weighted
/-!
# Mixed coefficients as tables
-/
noncomputable section
open scoped Classical BigOperators
open MvPolynomial
namespace PrimeBounds
namespace Circuit
variable {K I F : Type} [Field K] [Field F]

namespace Solve
open Circuit

variable {J L : Type} {d : ℕ}

variable [LinearOrder J] [Fintype I]
variable (φ : RF K I →+* F) (D : J → L → L → I → F)

def along (r : Row J L) : J → I → F := fun i => D i (r (some i,false)) (r (some i,true))

def marked (s : Finset J) (x : RF K I) : Row J L → F :=
  fun r => jet φ (along D r) s x

theorem marked_uses (s : Finset J) (x : RF K I) : Uses (feet s) (marked φ D s x) := by
  intro r t he
  refine jet_congr φ _ (d':=along D t) (fun i hi => ?_) x
  simp only [along,he (some i,false) (by simp [hi]),he (some i,true) (by simp [hi])]

theorem marked_single (i : J) (x : RF K I) : Uses (toes i) (marked φ D {i} x) := by
  simpa using marked_uses φ D {i} x

@[simp] theorem marked_empty (x : RF K I) :
    marked φ D ∅ x = fun _ => φ x := funext fun _ => jet_empty ..

theorem marked_start {s : Finset J} (hs : 2 ≤ s.card) {x : RF K I}
    (hx : x ∈ start K I) : marked φ D s x = 0 := by
  funext r
  rcases hx with hx|⟨i,rfl⟩
  · exact jet_still φ _ (Finset.card_pos.mp (by omega)) hx
  · exact jet_input φ _ hs _

theorem marked_lin {a : RF K I} (ha : a ∈ still K I) (s : Finset J) (x y : RF K I) :
    marked φ D s (x+a*y) = marked φ D s x + φ a • marked φ D s y := by
  funext r
  simp only [marked,jet_add,jet_linear φ _ ha,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem marked_mul (s : Finset J) (x y : RF K I) :
    marked φ D s (x*y) = ∑ t ∈ s.powerset, marked φ D t x * marked φ D (s \ t) y := by
  funext r
  simp only [marked,jet_mul,Finset.sum_apply,Pi.mul_apply]

variable {N : Type} [Fintype N] (y : N → L → F)

def output (s : Finset J) (v : N → RF K I) : Row J L → F :=
  fun r => ∑ n, marked φ D s (v n) r * y n (r (terminal J))

theorem output_uses (s : Finset J) (v : N → RF K I) : Uses (back s) (output φ D y s v) := by
  intro r t he
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [he _ (Finset.mem_insert_self ..),marked_uses φ D s (v n) r t
    (fun i h => he i (Finset.mem_insert_of_mem h))]

theorem output_zero {s : Finset J} (hs : s.Nonempty) {v : N → RF K I}
    (hv : ∀ n, v n ∈ still K I) : output φ D y s v = 0 := by
  funext r
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [marked,jet_still φ _ hs (hv i),zero_mul]

theorem output_lin {a : RF K I} (ha : a ∈ still K I) (s : Finset J) (u v : N → RF K I) :
    output φ D y s (u+a • v) = output φ D y s u + φ a • output φ D y s v := by
  funext r
  simp only [output,Pi.add_apply,Pi.smul_apply,smul_eq_mul,marked_lin φ D ha,
    add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]

theorem output_mul (s : Finset J) (a : RF K I) (v : N → RF K I) :
    output φ D y s (a • v) = ∑ t ∈ s.powerset, marked φ D t a * output φ D y (s \ t) v := by
  funext r
  simp only [output,Pi.smul_apply,smul_eq_mul,marked_mul,Finset.sum_apply,Pi.mul_apply,
    Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm

end Solve
end Circuit
end PrimeBounds
