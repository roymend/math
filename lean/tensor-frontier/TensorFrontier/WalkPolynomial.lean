import TensorFrontier.TriangleMass

/-!
# Certificates from three-step walk counts

The adjacency operator with a loop at every vertex is denoted by B.
The identity B³ = c² B + k J implies a two-sided quadratic estimate
off the constant functions. Only sums of squares are needed.
-/
noncomputable section
open Finset Real
open scoped Classical BigOperators
namespace TensorFrontier.Expanders

variable {V : Type} [Fintype V] {G : SimpleGraph V}

def B (G : SimpleGraph V) (f : V → ℝ) (x : V) := f x + applyA G f x

def prod (f g : V → ℝ) := ∑ i, f i * g i

def walkIdentity (G : SimpleGraph V) (c k : ℝ) : Prop :=
  ∀ (f : V → ℝ) i, B G (B G (B G f)) i = c^2 * B G f i + k * ∑ j, f j

def expansion (G : SimpleGraph V) (s : ℝ) : Prop :=
  ∀ f : V → ℝ, (∑ i, f i) = 0 → |prod f (applyA G f)| ≤ s * prod f f

def lowerForm (G : SimpleGraph V) (s : ℝ) : Prop :=
  ∀ f : V → ℝ, -s * prod f f ≤ prod f (applyA G f)

theorem prod_comm (f g : V → ℝ) : prod f g = prod g f := by simp [prod,mul_comm]

theorem prod_nn (f : V → ℝ) : 0 ≤ prod f f :=
  sum_nonneg fun _ _ => mul_self_nonneg _

theorem prod_pos {f : V → ℝ} (h : ∃ i, f i ≠ 0) : 0 < prod f f := by
  obtain ⟨i,hi⟩ := h
  exact sum_pos' (fun _ _ => mul_self_nonneg _) ⟨i,mem_univ _,mul_self_pos.mpr hi⟩

theorem prod_B (G : SimpleGraph V) (f g : V → ℝ) :
    prod f (B G g) = prod f g + prod f (applyA G g) := by
  simp only [prod,B,mul_add,sum_add_distrib]

theorem symmetric_B (G : SimpleGraph V) (f g : V → ℝ) :
    prod f (B G g) = prod (B G f) g := by
  rw [prod_comm (B G f),prod_B,prod_B,prod_comm f g]
  exact congrArg (_ + ·) (self_adjoint G f g)

theorem prod_scale (c : ℝ) (f g : V → ℝ) :
    prod f (fun i => c * g i) = c * prod f g := by
  simp only [prod,mul_sum,mul_left_comm c]

theorem square_bound (c : ℝ) (f g : V → ℝ) :
    0 ≤ prod f f - 2*c * prod f g + c^2 * prod g g := by
  simp only [prod,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  exact sum_nonneg fun i _ => by linarith only [sq_nonneg (f i - c * g i)]

variable {c k r s : ℝ}

theorem walkIdentity.norm (h : walkIdentity G c k) (hc : 0 < c)
    (f : V → ℝ) (hz : ∑ i, f i = 0) :
    prod (B G f) (B G f) ≤ c^2 * prod f f := by
  have e : B G (B G (B G f)) = fun i => c^2 * B G f i := by
    funext i
    rw [h f i,hz,mul_zero,add_zero]
  have q := square_bound (c^2) (B G (B G f)) f
  rw [← symmetric_B G (B G f) (B G (B G f)),e,prod_scale,
    ← symmetric_B G (B G f) f] at q
  apply le_of_mul_le_mul_left _ (pow_pos hc 2)
  linarith only [q]

theorem walkIdentity.expand (h : walkIdentity G c k) (hc : 0 < c) :
    expansion G (1+c) := by
  intro f hz
  have q := h.norm hc f hz
  have a := square_bound c (B G f) f
  have b := square_bound (-c) (B G f) f
  rw [prod_comm (B G f) f,prod_B G f f] at a b
  apply abs_le.mpr
  constructor
  · apply le_of_mul_le_mul_left _ hc
    linarith only [b,q]
  · apply le_of_mul_le_mul_left _ hc
    linarith only [a,q,mul_nonneg hc.le (prod_nn f)]

theorem regular.total (h : regular G r) (f : V → ℝ) :
    ∑ i, applyA G f i = r * ∑ i, f i := by
  have e := self_adjoint G (fun _ => 1) f
  simp only [one_mul,show ∀ x, applyA G (fun _ => 1) x = r from h,← sum_mul] at e
  rwa [mul_comm r]

theorem regular.shift (h : regular G r) (f : V → ℝ) (m : ℝ) (i : V) :
    applyA G (fun j => f j-m) i = applyA G f i - r*m := by
  rw [← h i]
  simp only [applyA,sum_mul,← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by split <;> ring

theorem expansion.lower [Nonempty V] (a : expansion G s) (h : regular G r)
    (hr : 0 ≤ r) (hs : 0 ≤ s) : lowerForm G s := by
  intro f
  let n : ℝ := Fintype.card V
  have hn : 0 < n := by unfold n; positivity
  let m := (∑ i, f i)/n
  have he : ∑ i, f i = n*m := (mul_div_cancel₀ _ hn.ne').symm
  let g (i : V) := f i - m
  have hm : ∑ i, g i = 0 := by
    simp only [g,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
    exact sub_eq_zero.mpr he
  have hf (i : V) : f i = g i + m := by simp [g]
  have hv (i : V) : applyA G f i = applyA G g i + r*m := by
    rw [show applyA G g i = _ from h.shift f m i,sub_add_cancel]
  have hg : ∑ i, applyA G g i = 0 := by rw [h.total,hm,mul_zero]
  have p : prod f f = prod g g + n*m^2 := by
    calc
      _ = ∑ i, (g i*g i + 2*m*g i + m^2) := by
        exact sum_congr rfl fun i _ => by rw [hf i];ring
      _ = _ := by simp [prod,sum_add_distrib,← mul_sum,hm,n]
  have q : prod f (applyA G f) = prod g (applyA G g) + r*n*m^2 := by
    calc
      _ = ∑ i, (g i * applyA G g i + r*m*g i + m*applyA G g i + r*m^2) := by
        exact sum_congr rfl fun i _ => by rw [hv i,hf i];ring
      _ = _ := by
        rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
          hm,hg,sum_const,card_univ,nsmul_eq_mul]
        unfold prod n
        ring
  rw [p,q]
  linarith only [(abs_le.mp (a g hm)).1,mul_nonneg (mul_nonneg hr hn.le) (sq_nonneg m),
    mul_nonneg (mul_nonneg hs hn.le) (sq_nonneg m)]

end TensorFrontier.Expanders
