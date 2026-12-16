import PrimeBounds.Routing

/-!
# Summing over a network without listing its paths

The inductive assertion ranges over every value available in the
current state, every live prefix and every multiplier on its front legs.
The list of occurrences is split as p ++ l, with p already processed.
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

variable [LinearOrder J] [Fintype I] [Fintype J] {N : Type} [Fintype N]
variable {φ : RF K I →+* F} {D : J → L → L → I → F}
variable {W : Submodule F (Row J L → F)} {y : N → L → F} {C : Finset (Cut J)}
variable {w : List (Operand (RF K I) N)} {σ : J ≃ Fin d} {cap : ℕ}

variable [DecidableEq N] {U : Set (RF K I)} {V : Set (N → RF K I)}
    {l : List (Operand (RF K I) N)}

omit [DecidableEq N] in
theorem Routed.add_linear {st : Strategy σ C} {s : ℕ} {u v : N → RF K I} {a : RF K I}
    (h : Routed φ D W y C σ st s u) (g : Routed φ D W y C σ st s v)
    (ha : a ∈ still K I) : Routed φ D W y C σ st s (u + a • v) := by
  intro P hp hs z hz
  rw [output_lin φ D y ha,mul_add,mul_smul_comm]
  exact W.add_mem (h _ hp hs z hz) (W.smul_mem _ (g _ hp hs z hz))

theorem Routed.base {st : Strategy σ C} {s : ℕ} {v : N → RF K I}
    (hv : v ∈ basic (RF K I) N) : Routed φ D W y C σ st s v := by
  intro P _ hs z _
  have h : ∀ n, v n ∈ still K I := by
    intro n
    rcases hv with rfl|⟨i,rfl⟩
    · exact zero_still
    · simp only [Pi.single_apply]
      split
      · exact one_still
      · exact zero_still
  rw [output_zero φ D y hs.missing h,mul_zero]
  exact W.zero_mem

theorem Weighted.route (h : Weighted (still K I) U l V) (st : Strategy σ C)
    (stop : Stops φ D W y C w)
    (bank : ∀ a ∈ U, ∀ s, Pays φ D W s a)
    (hc : 0 < cap) (hw : w.length ≤ d*cap) (off : Silenced φ D w σ cap) :
    ∀ p, w = p ++ l → ∀ v ∈ V, Routed φ D W y C σ st (p.length / cap) v := by
  induction h with
  | start => exact fun _ _ _ hv => Routed.base hv
  | @lin l V a x z _ ha hx hz ih =>
    rintro p he _ (rfl|hv)
    · exact (ih p he _ hx).add_linear (ih p he _ hz) ha
    · exact ih p he _ hv
  | @mul l V a x _ ha hx ih =>
    intro p he
    have hslot : p.length / cap < d := by
      rw [Nat.div_lt_iff_lt_mul hc]
      rw [he,List.length_append,List.length_cons] at hw
      omega
    have hm : (a,x) ∈ w := by rw [he]; simp
    have rec' (v) (hv : v ∈ V) : Routed φ D W y C σ st (p.length / cap) v := by
      have eq : w = (p ++ [(a,x)]) ++ l := by simpa using he
      exact (ih _ eq v hv).mono (Nat.div_le_div_right (by simp))
    rintro _ (rfl|hv)
    · exact (rec' x hx).weight stop hm hslot (off p a x l he) (bank a ha)
    · exact rec' _ hv

theorem Weighted.collect (h : Weighted (still K I) U w V) (st : Strategy σ C)
    (stop : Stops φ D W y C w) (bank : ∀ a ∈ U, ∀ s, Pays φ D W s a)
    (hd : 0 < d) (hc : 0 < cap) (hw : w.length ≤ d*cap) (off : Silenced φ D w σ cap)
    {v} (hv : v ∈ V) {z : Row J L → F} (hz : Uses (front ∅) z) :
    z * output φ D y Finset.univ v ∈ W := by
  have here := h.route st stop bank hc hw off [] (by simp) v hv ∅ st.start (safe_empty σ hd _) z hz
  simpa using here

end Solve
end Circuit
end PrimeBounds
