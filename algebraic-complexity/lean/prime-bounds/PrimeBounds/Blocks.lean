import PrimeBounds.WordBound
import PrimeBounds.Movement
/-!
# Parameters for the block reduction
-/
noncomputable section
open scoped Classical BigOperators
namespace PrimeBounds
namespace Path
open Circuit Circuit.Solve Filter
variable {k : ℕ}
namespace Sizes

variable {n s : ℕ}

def side (n : ℕ) := n / 4
def capacity (n : ℕ) := side n * side n - 1
def edges (n s : ℕ) := (6*s+2*n) / capacity n + 1
def block (n k : ℕ) := n / (2*(2*k+2))

theorem side_lower (hn : 100 ≤ n) : 2 ≤ side n ∧ n ≤ 8*side n := by
  unfold side
  omega

theorem capacity_bounds (hn : 100 ≤ n) :
    0 < capacity n ∧ capacity n < side n * side n ∧ n^2 ≤ 128 * capacity n := by
  obtain ⟨h₁,h₂⟩ := side_lower hn
  have h₃ := Nat.mul_le_mul h₁ h₁
  have h₄ := Nat.mul_le_mul h₂ h₂
  rw [show 8*side n * (8*side n) = 64*(side n*side n) by ring] at h₄
  rw [sq]
  unfold capacity
  omega

theorem edges_pos (n s : ℕ) : 0 < edges n s := Nat.succ_pos _

theorem fits (n k : ℕ) :
    side n + side n + (2*k+2)*block n k ≤ n := by
  have h := Nat.mul_div_le n (2*(2*k+2))
  rw [mul_assoc] at h
  unfold block side
  omega

theorem covered (hn : 100 ≤ n) (s : ℕ) :
    6*s+2*n ≤ (2*edges n s+1)*capacity n := by
  have h : 6*s+2*n < capacity n * edges n s := Nat.lt_mul_div_succ _ (capacity_bounds hn).1
  rw [mul_comm (capacity n)] at h
  exact h.le.trans (Nat.mul_le_mul_right _ (show edges n s ≤ 2*edges n s+1 by omega))

theorem width_bound (hn : 100 ≤ n) (s : ℕ) :
    width (edges n s) * (n:ℝ)^2 ≤ 1600*(s:ℝ) + 10*(n:ℝ)^2 := by
  let r := (6*s+2*n) / capacity n
  have h₁ := Nat.mul_le_mul_left r (capacity_bounds hn).2.2
  rw [show r*(128*capacity n) = 128*(r*capacity n) by ring] at h₁
  have h₂ : r*capacity n ≤ 6*s+2*n := Nat.div_mul_le_self ..
  have h₃ : 100*n ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul_right n hn
  have h₄ : (2*edges n s+2)*n^2 ≤ 1600*s+10*n^2 := by
    rw [show 2*edges n s+2 = 2*r+4 by unfold edges r; ring,add_mul,mul_assoc]
    omega
  unfold width
  exact_mod_cast h₄

theorem block_bounds (h : 4*(2*k+2) ≤ n) :
    0 < block n k ∧ block n k ≤ n ∧ n ≤ 4*(2*k+2)*block n k := by
  have h₁ : 0 < block n k := Nat.div_pos (by omega) (by omega)
  have h₂ : n < (2*(2*k+2))*(block n k+1) := Nat.lt_mul_div_succ _ (by omega)
  have h₃ : 2*(2*k+2) ≤ 2*(2*k+2)*block n k := Nat.le_mul_of_pos_right _ h₁
  refine ⟨h₁,Nat.div_le_self ..,?_⟩
  rw [mul_add,mul_one] at h₂
  rw [show 4*(2*k+2)*block n k = 2*(2*(2*k+2)*block n k) by ring]
  omega

end Sizes

end Path
end PrimeBounds
