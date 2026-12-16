import TensorFrontier.Primitive

/-!
# Logarithmic-square sparsity threshold

Only the smaller of the deletion and derivative branches is needed
for this bound. The recursive witness also avoids every individual
zero outside the prescribed set.
-/
noncomputable section
open Finset Polynomial
open scoped Classical BigOperators
namespace TensorFrontier.Moments

variable {J I L : Type} [Fintype J] [Field L]
    {s : Finset I} {d : I → J → ℕ} {c : I → L} {a : Orders J}

def cost (t k : ℕ) := (t+1)*(2*(k+t)+1)

theorem cost_step {k k' t : ℕ} (h : k' ≤ k+1) :
    cost t k' + (2*k+1) ≤ cost (t+1) k := by
  unfold cost
  have e : 2*(k'+t)+1 ≤ 2*(k+(t+1))+1 := by omega
  apply (Nat.add_le_add_right (Nat.mul_le_mul_left (t+1) e) (2*k+1)).trans
  rw [Nat.add_mul (t+1) 1, one_mul]
  omega

private theorem singleton_case {A : Finset J} {t : ℕ} {u : J → L} {r : ℕ}
    (hs : Distinct s d c) (hc : s.card ≤ 1) (hA : ∀ i ∈ s, ∀ j ∈ A, d i j = 0)
    (hu : Reach a r u) (hz : ∀ j, u j = 0 ↔ j ∈ A) (hr : r ≤ cost t A.card) :
    ∃ z : J → L, Reach a (cost t A.card) z ∧ (∀ j, z j = 0 ↔ j ∈ A) ∧ value s d c z ≠ 0 := by
  obtain ⟨i,hi⟩ := card_eq_one.mp (le_antisymm hc (card_pos.mpr hs.ne))
  have hin : i ∈ s := hi.symm ▸ mem_singleton_self i
  refine ⟨u,hu.mono hr,hz,?_⟩
  rw [value,hi,sum_singleton]
  apply mul_ne_zero (hs.nz i hin)
  exact prod_ne_zero_iff.mpr fun j _ => by
    by_cases hj : j ∈ A
    · simp [hA i hin j hj]
    · exact pow_ne_zero _ (mt (hz j).mp hj)

theorem sparse {K : Type} [Field K] [CharZero K] [Algebra K L] [CharZero L] [IsAlgClosed L]
    (rich : Rich K L) (a : Orders J) (t : ℕ) (A : Finset J)
    (hs : Distinct s d c) (hc : s.card ≤ 2^t) (hA : ∀ i ∈ s, ∀ j ∈ A, d i j = 0) :
    ∃ z : J → L, Reach a (cost t A.card) z ∧ (∀ j, z j = 0 ↔ j ∈ A) ∧ value s d c z ≠ 0 := by
  induction t generalizing s d c A with
  | zero =>
    obtain ⟨v,hv,hz⟩ := block rich a A
    exact singleton_case hs (by simpa using hc) hA hv hz (by simp [cost])
  | succ t ih =>
    obtain ⟨v,hv,zv⟩ := block rich a A
    by_cases small : s.card ≤ 1
    · exact singleton_case hs small hA hv zv (by
        exact (Nat.le_add_left _ (cost t A.card)).trans (cost_step (by omega)))
    obtain ⟨m,p,good,eq,miss⟩ := primitive hs
    have hp (i) (hi : i ∈ s) (j) (hj : j ∈ A) : p i j = 0 := by
      have h := hA i hi j hj
      rw [eq i hi,Pi.add_apply] at h
      omega
    have somevar : ∃ i ∈ s, ∃ j, 0 < p i j := by
      by_contra! no
      apply small
      exact card_le_one.mpr (fun i hi j hj => good.inj hi hj (funext fun k =>
        (Nat.eq_zero_of_le_zero (no i hi k)).trans (Nat.eq_zero_of_le_zero (no j hj k)).symm))
    obtain ⟨b,hb,hne⟩ := choose_least a somevar
    have out : b ∉ A := by
      obtain ⟨i,hi⟩ := hne
      obtain ⟨hi,ht⟩ := mem_filter.mp hi
      exact fun he => ht.ne' (hp i hi b he)
    suffices ∃ z : J → L, Reach a (cost (t+1) A.card) z ∧
        (∀ j, z j = 0 ↔ j ∈ A) ∧ value s p c z ≠ 0 by
      obtain ⟨z,hz,zz,nz⟩ := this
      exact ⟨z,hz,zz,recover hs.ne eq hA zz nz⟩
    by_cases hd : (pos s p b).card ≤ 2^t
    · have hdA (i) (hi : i ∈ pos s p b) (j) (hj : j ∈ A) : reduced p b i j = 0 := by
        simp [reduced,drop,hp i (mem_filter.mp hi).1 j hj]
      obtain ⟨u,hu,zu,nu⟩ := ih A (good.deriv hne) hd hdA
      have hn : along a s p c u v ≠ 0 := by
        intro hz
        have h := congrArg (fun P : Polynomial L => P.coeff (a b)) hz
        simp only [leading hb,coeff_zero] at h
        exact mul_ne_zero (mt (zv b).mp out) nu h
      obtain ⟨z,hz,zz,nz⟩ := perturb hu hv (fun j => (zu j).mpr) zv hn
      exact ⟨z,hz.mono (cost_step (by omega)),zz,nz⟩
    · have ha : (absent s p b).card ≤ 2^t := by
        have e : (pos s p b).card + (absent s p b).card = s.card :=
          card_filter_add_card_filter_not _
        rw [pow_succ] at hc
        omega
      obtain ⟨i,hi,hz⟩ := miss b
      have ne : (absent s p b).Nonempty := ⟨i,mem_filter.mpr ⟨hi,by omega⟩⟩
      have haA (l) (hl : l ∈ absent s p b) (j) (hj : j ∈ insert b A) : p l j = 0 := by
        obtain ⟨hl,h⟩ := mem_filter.mp hl
        rcases mem_insert.mp hj with rfl | hj
        · omega
        · exact hp l hl j hj
      obtain ⟨u,hu,zu,nu⟩ := ih (insert b A) (good.restrict ne (filter_subset _ _)) ha haA
      have hn : along a s p c u v ≠ 0 := by
        intro hz'
        apply nu
        rw [← delete_variable ((zu b).mpr (mem_insert_self ..)),← along_origin (a := a) (v := v),
          hz',coeff_zero]
      obtain ⟨z,hr,zz,nz⟩ := perturb hu hv
        (fun j hj => (zu j).mpr (mem_insert_of_mem hj)) zv hn
      exact ⟨z,hr.mono (cost_step (card_insert_le _ _)),zz,nz⟩

end TensorFrontier.Moments
