import TensorFrontier.MaskGame

/-!
# Counting width forces bounded deletion for boundedly many row types

The bound is uniform over all aspect ratios. It also works for
a separate nonzero rational normalization at each instance.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj.Saturated

open MvPolynomial Parity
variable {n m k d : ℕ} {M : Fin n → Fin m → Bool}
  (A : Side M k (alphabet k)) (B : Side (Function.swap M) k (alphabet k)) (o : Fin k)

def accepted (c : Row k) : ℕ :=
  ∑ a : Fin k → Letter k, ∑ b : Fin k → Letter k,
    if accepts c a b then count A B a b else 0

theorem evaluated (c : Row k) :
    readValue (output A B (test c)) = (contrast A B : ℚ)^Sq k * (accepted A B c : ℚ) := by
  have h (a b) : target (test c) a b = if accepts c a b then 1 else 0 := by
    by_cases e : accepts c a b
    · rw [ite_eq_left e]
      exact prod_eq_one fun p _ => ite_eq_left (e p)
    rw [ite_eq_right e]
    obtain ⟨p,hp⟩ := not_forall.mp e
    exact prod_eq_zero (mem_univ p) (ite_eq_right hp)
  simp only [readValue,output,h,accepted,map_mul,map_pow,map_intCast,map_sum,
    eval_C,Nat.cast_sum]
  apply congrArg (_ * ·)
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by split <;> simp

include o in
theorem obstruction (L : Layout M k (alphabet k)) (room : d+1 < k) :
    ¬ Counting.WidthLE d (calculate M) := by
  intro w
  let z : Fin k → Letter k := fun _ => unpack.symm 0
  have h : accepts 0 z z := fun _ => zero_test _ _
  have pos : 0 < accepted L.rows L.cols (0 : Row k) := by
    unfold accepted
    refine sum_pos' (fun _ _ => Nat.zero_le _) ⟨z,mem_univ _,?_⟩
    refine sum_pos' (fun _ _ => Nat.zero_le _) ⟨z,mem_univ _,?_⟩
    rw [ite_eq_left h]
    exact positive L.rows L.cols z z
  have zero : accepted L.rows L.cols (unitBit o 1) = 0 :=
    sum_eq_zero fun a _ => sum_eq_zero fun b _ => ite_eq_right (impossible o a b)
  have eq := agree_output L.rows L.cols o (unitBit o 1) room w
  rw [evaluated,evaluated,zero,Nat.cast_zero,mul_zero] at eq
  exact mul_ne_zero (pow_ne_zero _ (contrast_ne L)) (Nat.cast_ne_zero.mpr pos.ne') eq

theorem mem_types {I J : Type} [Fintype I] (P : I → J → Bool) (t : J → Bool) :
    t ∈ types P ↔ ∃ x, P x = t := by
  simp [types]

theorem other_types (M : Fin n → Fin m → Bool) :
    (types (Function.swap M)).card ≤ 2^(types M).card := by
  let f (t : ↥(types (Function.swap M))) (u : ↥(types M)) :=
    u.val ((mem_types _ _).mp t.property).choose
  have e (t : ↥(types (Function.swap M))) (x : Fin n) :
      f t ⟨M x,(mem_types M _).mpr ⟨x,rfl⟩⟩ = t.val x :=
    congrFun ((mem_types _ _).mp t.property).choose_spec x
  have inj : Function.Injective f := by
    intro a b h
    exact Subtype.ext (funext fun x => (e a x).symm.trans ((congrFun h _).trans (e b x)))
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective f inj

def limit (D : ℕ) := max D (2^D)

theorem type_bound {D : ℕ} (b : (types M).card ≤ D) :
    (types M).card ≤ limit D ∧ (types (Function.swap M)).card ≤ limit D :=
  ⟨b.trans (le_max_left ..), (other_types M).trans
    ((Nat.pow_le_pow_right (by decide : 0 < 2) b).trans (le_max_right ..))⟩

def forced (D d : ℕ) := threshold (limit D) (d+2) (2^(d+2))

theorem counting_forces_deletion {D : ℕ} (b : (types M).card ≤ D)
    {a : ℚ} (ha : a ≠ 0) (h : Counting.WidthLE d (fun X => a * calculate M X)) :
    Thin M (forced D d) := by
  have w : Counting.WidthLE d (calculate M) := fun X Y e => mul_left_cancel₀ ha (h X Y e)
  have nz : NeZero (alphabet (d+2)) := ⟨by rw [alphabet_size];positivity⟩
  rcases layout_or_thin (d+2) (alphabet (d+2)) (type_bound b).1 (type_bound b).2 with l|e
  · obtain ⟨L⟩ := l
    exact (obstruction (0 : Fin (d+2)) L (by omega) w).elim
  simpa [forced,alphabet_size] using e

end TensorFrontier.Hom.Inj.Saturated
