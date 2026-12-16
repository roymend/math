import PrimeBounds.Labels
/-!
# Charging a single application of a weight

If the weight receives several markers, charge the preprocessor.
If it receives one marker, apply the stopping rule. A continuing
prefix must still be safe in the current interval.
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
variable [Fintype J] (W : Submodule F (Row J L → F))

variable {N : Type} [Fintype N] (y : N → L → F)
variable (C : Finset (Cut J)) (w : List (Operand (RF K I) N))
variable (σ : J ≃ Fin d) (cap : ℕ)

def Silenced : Prop :=
  ∀ p a v l, w = p ++ (a,v) :: l → ∀ i : J,
    (σ i).val = p.length / cap → marked φ D {i} a = 0

def Routed (st : Strategy σ C) (slot : ℕ) (v : N → RF K I) : Prop :=
  ∀ P : Finset J, st.live P → Safe σ P slot →
    ∀ z : Row J L → F, Uses (front P) z → z * output φ D y Pᶜ v ∈ W

variable {φ D W y C w σ cap} {st : Strategy σ C} {v : N → RF K I} {a : RF K I} {slot : ℕ}

theorem Routed.mono (h : Routed φ D W y C σ st slot v) {j : ℕ} (hle : j ≤ slot) :
    Routed φ D W y C σ st j v :=
  fun P hp hs => h P hp (hs.mono hle)

theorem Routed.one (h : Routed φ D W y C σ st slot v) (stop : Stops φ D W y C w)
    (ha : (a,v) ∈ w) (ht : slot < d)
    (hn : ∀ i, (σ i).val = slot → marked φ D {i} a = 0)
    {P : Finset J} (hp : st.live P) (hs : Safe σ P slot)
    {z : Row J L → F} (hz : Uses (front P) z) (i : J) (hi : i ∉ P) :
    z * (marked φ D {i} a * output φ D y (Pᶜ \ {i}) v) ∈ W := by
  have he : Pᶜ \ {i} = (insert i P)ᶜ := by ext; simp [and_comm]
  rw [he,← mul_assoc]
  by_cases en : (σ i).val = slot
  · rw [hn _ en,mul_zero,zero_mul]
    exact W.zero_mem
  have hzi := front_extend hz i (marked_single φ D i a)
  rcases st.step P i hp hi with cut|cut|⟨live,hp'⟩
  · exact stop.single P i cut _ _ ha _ hz
  · exact stop.split _ cut _ _ ha _ hzi
  · exact h _ live (hs.step ht en hp') _ hzi

theorem Routed.weight (h : Routed φ D W y C σ st slot v) (stop : Stops φ D W y C w)
    (ha : (a,v) ∈ w) (ht : slot < d)
    (hn : ∀ i, (σ i).val = slot → marked φ D {i} a = 0)
    (bank : ∀ s, Pays φ D W s a) : Routed φ D W y C σ st slot (a • v) := by
  intro P hp hs z hz
  rw [output_mul,Finset.mul_sum]
  refine W.sum_mem fun t he => ?_
  have hm := Finset.mem_powerset.mp he
  by_cases hc : 2 ≤ t.card
  · rw [mul_comm (marked φ D t a),← mul_assoc]
    exact bank _ hc _ ((away_front hz hm).mul (away_back (output_uses φ D y _ _)))
  by_cases he' : t.card = 0
  · rw [Finset.card_eq_zero.mp he',Finset.sdiff_empty,marked_empty,← mul_assoc]
    exact h _ hp hs _ (hz.mul (Uses.const _ _))
  obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (by omega : t.card = 1)
  exact h.one stop ha ht hn hp hs hz i (Finset.mem_compl.mp (hm (Finset.mem_singleton_self i)))

end Solve
end Circuit
end PrimeBounds
