import TensorFrontier.WireTags

/-!
# A quantitative circuit bound at fixed capacities

The rate γ may approach 1/√(8d) for d designated blocks. If one
block is too large for the signed weights, its input count gives
the same bound. The error constant is uniform in the alphabet,
the weights, and the choice of the functions covering the box.
-/
noncomputable section
open Finset MvPolynomial OAI OAI.Hierarchy OAI.Computability.VPVNP
open OAI.Computability.BorderVNP ABPFirstCut
open scoped Classical BigOperators
namespace TensorFrontier.Robust

variable {k q n s t d r c L W Q : ℕ} {F K I H σ : Type} [Field F] [Field K]
open Placement
variable {a : Fin k → ℕ} {γ b H' C₀ : ℝ}

theorem big_mass {D A : Type} [Fintype D] [Fintype A] [DecidableEq D]
    (rate : 8*(Fintype.card D:ℝ)*γ^2 < 1) {f : A → D} {u : D}
    (big : Fintype.card A < 4 * countAt f u) :
    γ * Fintype.card A ≤ countAt f u := by
  rcases lt_or_ge (Fintype.card D) 2 with one|two
  · have sub : Subsingleton D := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have all : countAt f u = Fintype.card A := by simp [countAt,Subsingleton.elim (f _) u]
    have : Fintype.card D = 1 := Nat.le_antisymm (by omega) (Fintype.card_pos_iff.mpr ⟨u⟩)
    rw [this,Nat.cast_one] at rate
    rw [all]
    exact mul_le_of_le_one_left (by positivity) (by nlinarith)
  have ge : (2:ℝ) ≤ Fintype.card D := by exact_mod_cast two
  have le : γ ≤ 1/4 := by nlinarith [mul_le_mul_of_nonneg_right ge (sq_nonneg γ)]
  have size : (Fintype.card A:ℝ) < 4*countAt f u := by exact_mod_cast big
  exact (mul_le_mul_of_nonneg_right le (Nat.cast_nonneg _)).trans (by linarith)

theorem from_inputs {B M : ℕ} (ht : 2 ≤ t) (bound : t^(W*M) ≤ 2*s+1)
    (big : γ*B ≤ (M:ℝ)) :
    γ*B*W*Real.logb 2 t ≤ Real.logb 2 (↑(2*s+1 : ℕ)) := by
  have pos : 0 < t := by omega
  have up := Real.logb_le_logb_of_le (b := 2) (by norm_num)
    (by positivity : (0:ℝ) < (t:ℝ)^(W*M)) (by exact_mod_cast bound :
      (t:ℝ)^(W*M) ≤ ↑(2*s+1 : ℕ))
  rw [Real.logb_pow,Nat.cast_mul,mul_comm (W:ℝ)] at up
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right big (Nat.cast_nonneg _)) (log_size t)).trans up

theorem log_allow (s : ℕ) : Real.logb 2 s ≤ Real.logb 2 (↑(2*s+1 : ℕ)) := by
  by_cases e : s = 0
  · simp [e]
  exact Real.logb_le_logb_of_le (by norm_num) (by positivity)
    (by exact_mod_cast (show s ≤ 2*s+1 by omega))

theorem fixed_bundle (input : State.EuclideanInput F)
    (hr : 2 ≤ r) (hk : r ≤ k) (hc : 0 < c) (ne : 0 < Fintype.card (Atom a))
    (hg : 0 < γ) (rate : 8*(blocks k r:ℝ)*γ^2 < 1)
    (size : W = 2*c*Fintype.card (Atom a)) :
    ∃ C : ℝ, ∀ {q t s : ℕ} {w : Word k q → AlgebraicClosure F}, 2 ≤ t →
      Covers (support w) (t^W) a → Budget r s w →
      γ * (Fintype.card (Atom a):ℝ) * W * Real.logb 2 t ≤
        Real.logb 2 (↑(2*s+1 : ℕ)) + C * Real.sqrt (Real.logb 2 t) := by
  have : Nonempty (Atom a) := Fintype.card_pos_iff.mp ne
  let b := region r a
  let d : ℝ := Fintype.card (Block k r)
  have pos : 0 < d := by unfold d;positivity
  have rate' : 8*d*γ^2 < 1 := by simpa [d,Block] using rate
  by_cases little : Placement.Small b
  · let η := 2 * γ * Real.sqrt d
    have admissible : 2*η^2 < 1 := by
      rw [show 2*η^2 = 8*d*γ^2 by unfold η;rw [mul_pow,Real.sq_sqrt pos.le];ring]
      exact rate'
    let δ := Block.designated (by omega : 0 < r) hk
    obtain ⟨C,price⟩ := bundle_price input admissible (by unfold η;positivity) hc little δ
    refine ⟨C,?_⟩
    intro q t s w ht box budget
    obtain ⟨read,dec⟩ := decode (by omega : 0 < t) size box
    have good (i : Ends (Atom a) c) : vertex i ∈ (owner b δ i).val :=
      Block.assigned (by omega) hk _
    obtain ⟨Y,full⟩ := WireTest.full hr hk good dec
    have e : scale b c η / 2 = γ * Fintype.card (Atom a) * W := by
      change 2*(c:ℝ)*η*(Fintype.card (Atom a):ℝ)^2/Real.sqrt d / 2 = _
      rw [size]
      push_cast
      unfold η
      field_simp
    rw [← e]
    exact (price Y _ ht full budget).trans (add_le_add_left (log_allow s) _)
  unfold Placement.Small at little
  push Not at little
  obtain ⟨u,big⟩ := little
  refine ⟨0,?_⟩
  intro q t s w ht box budget
  obtain ⟨read,dec⟩ := decode (by omega : 0 < t) size box
  rw [zero_mul,add_zero,size]
  exact from_inputs ht (large_slot hr hk (by omega) dec budget u) (big_mass rate' big)


end TensorFrontier.Robust
