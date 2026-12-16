import TensorFrontier.RectLocal

/-!
# A size hypothesis for the counting-width implication

A schedule lists the numbers of rows and columns used by the
instances. Comparability is imposed only when both sides are large.
There is no monotonicity hypothesis on the schedule or the family.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Rectangular

def Moderate (f : ℕ → ℕ) := ∃ k : ℕ, ∀ n, f n ≤ (n+2)^k

namespace Moderate
variable {f g : ℕ → ℕ}

theorem const (a : ℕ) : Moderate (fun _ => a) :=
  ⟨a,fun n => (Nat.lt_two_pow_self (n := a)).le.trans
    (Nat.pow_le_pow_left (by omega : 2 ≤ n+2) a)⟩

theorem id : Moderate (fun n => n) := ⟨1,by simp⟩

theorem mul (a : Moderate f) (b : Moderate g) :
    Moderate (fun n => f n * g n) := by
  obtain ⟨i,h⟩ := a
  obtain ⟨j,t⟩ := b
  exact ⟨i+j,fun n => by rw [pow_add];exact Nat.mul_le_mul (h n) (t n)⟩

theorem add (a : Moderate f) (b : Moderate g) :
    Moderate (fun n => f n + g n) := by
  obtain ⟨i,h⟩ := a
  obtain ⟨j,t⟩ := b
  refine ⟨max i j + 1,fun n => ?_⟩
  have x := (h n).trans (Nat.pow_le_pow_right (by omega : 0 < n+2) (le_max_left i j))
  have y := (t n).trans (Nat.pow_le_pow_right (by omega : 0 < n+2) (le_max_right i j))
  rw [pow_succ]
  exact (Nat.add_le_add x y).trans (by rw [← mul_two];gcongr;omega)

theorem pow (a : Moderate f) (k : ℕ) : Moderate (fun n => f n ^ k) := by
  obtain ⟨i,h⟩ := a
  exact ⟨i*k,fun n => by rw [pow_mul];exact Nat.pow_le_pow_left (h n) k⟩

end Moderate

variable {I F : Type} [Field F] (n m : I → ℕ)

def Comparable := ∃ p H : ℕ, ∀ i, H ≤ min (n i) (m i) →
  n i + m i ≤ min (n i) (m i) ^ p

abbrev Family := ∀ i, Poly F (Fin (n i)) (Fin (m i))

variable {n m}
def SmallOrbits (P : Family (F := F) n m) :=
  ∃ s, Moderate s ∧ ∀ i, ∃ D : Circuit F (Fin (n i)) (Fin (m i)),
    D.val D.root = P i ∧ D.Orbits (s (n i + m i))

def SmallRigid (P : Family (F := F) n m) :=
  ∃ s, Moderate s ∧ ∀ i, ∃ D : Circuit F (Fin (n i)) (Fin (m i)),
    D.val D.root = P i ∧ D.Rigid ∧ D.size ≤ s (n i + m i)

def Bounded [CharZero F] (P : Family (F := F) n m) :=
  ∃ d, ∀ i X Y, Counting.Indist d X Y → read F X (P i) = read F Y (P i)

variable {P : Family (F := F) n m}

theorem SmallRigid.orbits (h : SmallRigid P) : SmallOrbits P := by
  obtain ⟨s,t,b⟩ := h
  refine ⟨s,t,fun i => ?_⟩
  obtain ⟨D,r,u,v⟩ := b i
  exact ⟨D,r,u.orbits v⟩

theorem Comparable.side {s} (c : Comparable n m) (u : Moderate s) :
    ∃ b N, Ready b N ∧ ∀ i x, (x = n i ∨ x = m i) → N ≤ x →
      s (n i + m i) ≤ x^b := by
  obtain ⟨p,H,h⟩ := c
  obtain ⟨k,t⟩ := u
  obtain ⟨N,a⟩ := ready ((p+3)*k)
  refine ⟨_,N+H+2,fun r e => a r (by omega),fun i x w z => ?_⟩
  have e : 2 ≤ x := by omega
  have v : n i + m i + 2 ≤ x^(p+3) := by
    have l : n i + m i ≤ x^(p+2) := by
      by_cases big : H ≤ min (n i) (m i)
      · exact ((h i big).trans (Nat.pow_le_pow_left (by omega : min (n i) (m i) ≤ x) p)).trans
          (Nat.pow_le_pow_right (by omega) (by omega))
      have y : 2*x ≤ x^(p+2) := by
        refine le_trans ?_ (Nat.pow_le_pow_right (by omega : 0 < x) (by omega : 2 ≤ p+2))
        rw [pow_two]
        exact Nat.mul_le_mul_right _ e
      omega
    have f : 2 ≤ x^(p+2) := by
      apply e.trans
      simpa using Nat.pow_le_pow_right (by omega : 0 < x) (by omega : 1 ≤ p+2)
    rw [pow_succ]
    exact (Nat.add_le_add l f).trans (by rw [← mul_two];exact Nat.mul_le_mul_left _ e)
  rw [pow_mul]
  exact (t _).trans (Nat.pow_le_pow_left v _)

theorem SmallOrbits.width [CharZero F] (h : SmallOrbits P) (c : Comparable n m) :
    Bounded P := by
  obtain ⟨s,u,e⟩ := h
  obtain ⟨b,N,a,t⟩ := c.side u
  refine ⟨6*(2*b+1+N),fun i X Y eq => ?_⟩
  obtain ⟨D,r,f⟩ := e i
  rw [← r]
  exact f.width a (t i _ (.inl rfl)) (t i _ (.inr rfl)) eq

end TensorFrontier.Hom.Rectangular
