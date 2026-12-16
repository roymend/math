import TensorFrontier.Fibers

/-!
# Surjecting a large set onto a box by coordinate maps

The functions may depend on the entire support. Once chosen, each
reads just one letter. The conclusion covers every tuple in the box,
which makes it possible to work with full wire support throughout.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Robust

variable {k n q Q T B L r m : ℕ}


def Covers (A : Finset (Word k q)) (Q : ℕ) (a : Fin k → ℕ) :=
  ∃ f : Fin k → Fin q → ℕ, ∀ y : Fin k → ℕ, (∀ i, y i < Q^a i) →
    ∃ x ∈ A, ∀ i, f i (x i) = y i

theorem hit_all (Y : Finset (Word k q)) (S : Word k q → Finset (Fin q))
    {a : ℕ} (big : L+2 ≤ Q) (hq : q ≤ Q^(L+1)) (ha : a ≤ L+1)
    (cover : ∀ y ∈ Y, 0 < (S y).card ∧ (a ≠ 0 → Q*Q^a ≤ (S y).card))
    (room : Q^((k+1)*(L+1)) < 2^Q) :
    ∃ f : Fin q → ℕ, ∀ y ∈ Y, ∀ i < Q^a, ∃ x ∈ S y, f x = i := by
  by_cases h : a = 0
  · refine ⟨fun _ => 0,fun y hy i hi => ?_⟩
    obtain ⟨x,hx⟩ := card_pos.mp (cover y hy).1
    rw [h,pow_zero] at hi
    exact ⟨x,hx,by change 0 = i;omega⟩
  have hQ : 0 < Q := by omega
  have few : Y.card * Q^a < 2^Q := by
    have s : Y.card ≤ q^k := by simpa [Word,Fintype.card_fun] using card_le_univ Y
    apply lt_of_le_of_lt _ room
    apply (Nat.mul_le_mul (s.trans (Nat.pow_le_pow_left hq _)) (Nat.pow_le_pow_right hQ ha)).trans
    rw [mul_comm (k+1),pow_mul,pow_succ _ k]
  obtain ⟨f,hf⟩ := buckets Y S (by positivity) (fun y hy => (cover y hy).2 h) few
  refine ⟨fun x => (f x).val,fun y hy i hi => ?_⟩
  obtain ⟨x,hx,eq⟩ := hf y hy ⟨i,hi⟩
  exact ⟨x,hx,congrArg Fin.val eq⟩

theorem boxes {A : Finset (Word k q)} (pos : A.Nonempty) (big : L+2 ≤ Q)
    (hq : q ≤ Q^(L+1)) (room : Q^((k+1)*(L+1)) < 2^Q) :
    ∃ a : Fin k → ℕ, (∀ i, a i ≤ L+1) ∧
      A.card ≤ Q^((∑ i, a i) + 3*k) ∧ Covers A Q a := by
  have hQ : 0 < Q := by omega
  induction k with
  | zero =>
    obtain ⟨x,hx⟩ := pos
    refine ⟨fun _ => 0,by simp,?_,fun _ _ => 0,fun _ _ => ⟨x,hx,by simp⟩⟩
    simpa [Word,Fintype.card_fun] using card_le_univ A
  | succ k ih =>
    obtain ⟨Y,b,ne,bl,size,cover⟩ := slice pos big hq
    have room' : Q^((k+1)*(L+1)) < 2^Q := lt_of_le_of_lt
      (Nat.pow_le_pow_right hQ (Nat.mul_le_mul_right _ (Nat.le_succ _))) room
    obtain ⟨f,good⟩ := hit_all Y _ big hq bl cover room'
    obtain ⟨a,ha,s,g,hg⟩ := ih ne room'
    let d : Fin (k+1) → ℕ := Fin.cons b a
    let l : Fin (k+1) → Fin q → ℕ := Fin.cons f g
    refine ⟨d,?_,?_,l,?_⟩
    · intro i
      cases i using Fin.cases
      · simpa [d] using bl
      · next j => simpa [d] using ha j
    · apply size.trans ((Nat.mul_le_mul_right _ s).trans ?_)
      rw [← pow_add,Fin.sum_univ_succ]
      simp only [d,Fin.cons_zero,Fin.cons_succ]
      apply Nat.pow_le_pow_right hQ
      omega
    · intro y hy
      obtain ⟨z,hz,eq⟩ := hg (fun i => y i.succ) (fun i => by simpa [d] using hy i.succ)
      obtain ⟨v,hv,ev⟩ := good z hz (y 0) (by simpa [d] using hy 0)
      refine ⟨Fin.cons v z,(neigh ..).mp hv,?_⟩
      intro i
      cases i using Fin.cases
      · simpa [l] using ev
      · next j => simpa [l] using eq j


end TensorFrontier.Robust
