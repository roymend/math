import TensorFrontier.BoxPrice

/-!
# Uniformity over all admissible box lengths

Choose a common multiple of twice every positive total capacity
that can arise. Only finitely many placements are then needed.
-/
noncomputable section
open Finset MvPolynomial OAI OAI.Hierarchy OAI.Computability.VPVNP
open OAI.Computability.BorderVNP ABPFirstCut
open scoped Classical BigOperators
namespace TensorFrontier.Robust

variable {k q n s t d r c L W Q : ℕ} {F K I H σ : Type} [Field F] [Field K]
open Placement
variable {a : Fin k → ℕ} {γ b H' C₀ : ℝ}

def multiplier (k L : ℕ) := 2 * (k*(L+1)).factorial

theorem multiplier_pos (k L : ℕ) : 0 < multiplier k L := by
  exact Nat.mul_pos (by decide) (Nat.factorial_pos _)

theorem copies (small : ∀ i, a i ≤ L+1) (pos : 0 < Fintype.card (Atom a)) :
    ∃ c, 0 < c ∧ multiplier k L = 2*c*Fintype.card (Atom a) := by
  have le : Fintype.card (Atom a) ≤ k*(L+1) := by
    rw [atom_count]
    simpa using sum_le_sum (s := univ) (fun i _ => small i)
  obtain ⟨c,e⟩ := Nat.dvd_factorial pos le
  have hc : 0 < c := by
    have h := Nat.factorial_pos (k*(L+1))
    rw [e] at h
    exact Nat.pos_of_mul_pos_left h
  exact ⟨c,hc,by rw [multiplier,e];ring⟩

def Estimate (F : Type) [Field F] (r W : ℕ) (γ : ℝ) (a : Fin k → ℕ) (C : ℝ) :=
  ∀ {q t s : ℕ} {w : Word k q → AlgebraicClosure F}, 2 ≤ t →
    Covers (support w) (t^W) a → Budget r s w →
    γ * (↑(∑ i, a i):ℝ) * W * Real.logb 2 t ≤
      Real.logb 2 (↑(2*s+1 : ℕ)) + C * Real.sqrt (Real.logb 2 t)

theorem fixed_lengths (input : State.EuclideanInput F)
    (hr : 2 ≤ r) (hk : r ≤ k) (hg : 0 < γ) (rate : 8*(blocks k r:ℝ)*γ^2 < 1)
    (small : ∀ i, a i ≤ L+1) :
    ∃ C, Estimate F r (multiplier k L) γ a C := by
  by_cases h : 0 < Fintype.card (Atom a)
  · obtain ⟨c,hc,size⟩ := copies small h
    obtain ⟨C,good⟩ := fixed_bundle input hr hk hc h hg rate size
    refine ⟨C,?_⟩
    intro q t s w ht hbox hs
    rw [← atom_count]
    exact good ht hbox hs
  have e : (∑ i, a i) = 0 := (atom_count a).symm.trans (Nat.eq_zero_of_not_pos h)
  refine ⟨0,?_⟩
  intro q t s w ht hbox hs
  rw [e,Nat.cast_zero,mul_zero,zero_mul,zero_mul,zero_mul,add_zero]
  exact log_size _

theorem uniform (input : State.EuclideanInput F) (hr : 2 ≤ r) (hk : r ≤ k)
    (hg : 0 < γ) (rate : 8*(blocks k r:ℝ)*γ^2 < 1) (L : ℕ) :
    ∃ C, ∀ a : Fin k → ℕ, (∀ i, a i ≤ L+1) → Estimate F r (multiplier k L) γ a C := by
  let J := Fin k → Fin (L+2)
  let val (x : J) : Fin k → ℕ := fun i => (x i).val
  have every (x : J) : ∃ C, Estimate F r (multiplier k L) γ (val x) C :=
    fixed_lengths input hr hk hg rate (fun i => Nat.le_of_lt_succ (x i).isLt)
  choose C hc using every
  obtain ⟨m,_,maximal⟩ := exists_max_image (univ : Finset J) C univ_nonempty
  refine ⟨C m,?_⟩
  intro a ha q t s w ht box hs
  let x : J := fun i => ⟨a i,Nat.lt_succ_of_le (ha i)⟩
  exact (hc x ht box hs).trans (by gcongr;exact maximal x (mem_univ _))


end TensorFrontier.Robust
