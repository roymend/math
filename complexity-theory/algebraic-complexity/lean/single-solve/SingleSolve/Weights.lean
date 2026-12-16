import SingleSolve.Orbit
namespace SingleSolve
noncomputable section
variable {n : ℕ}

def wt (h : Fin n → ℕ) (a : Fin n →₀ ℕ) := ∑ j, h j * a j

lemma adjust (h : Fin n → ℕ) (k : ℕ) (j : Fin n) (a : Fin n →₀ ℕ) :
    wt (fun i => k*h i + if i=j then 1 else 0) a = k*wt h a + a j := by
  simp [wt,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]

lemma separate (S : Finset (Fin n →₀ ℕ)) (T : Finset ((Fin n →₀ ℕ) × (Fin n →₀ ℕ)))
    (hT : T ⊆ S ×ˢ S) :
    ∃ h : Fin n → ℕ, StrictMono h ∧ ∀ p ∈ T, p.1 ≠ p.2 → wt h p.1 ≠ wt h p.2 := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨Fin.val,fun _ _ h => h,by simp⟩
  | @insert p T _ ih =>
    obtain ⟨h,hm,hg⟩ := ih (fun _ ha => hT (Finset.mem_insert_of_mem ha))
    by_cases he : p.1 = p.2
    · exact ⟨h,hm,by intro x hx; rcases Finset.mem_insert.mp hx with rfl|e
                     · simp [he]
                     · exact hg _ e⟩
    obtain ⟨j,hj⟩ : ∃ j, p.1 j ≠ p.2 j := by
      by_contra! H
      exact he (Finsupp.ext H)
    let k := S.sup (fun a => a j) + 2
    have hk : 1 < k := by unfold k; omega
    have sm (a : Fin n →₀ ℕ) (ha : a ∈ S) : a j < k := by
      have e := Finset.le_sup (f := fun b => b j) ha
      unfold k; omega
    refine ⟨fun i => k*h i + if i=j then 1 else 0,?_,?_⟩
    · intro i l hil
      have H := Nat.mul_le_mul_left k (show h i + 1 ≤ h l from hm hil)
      rw [Nat.mul_add,Nat.mul_one] at H
      dsimp; split_ifs <;> omega
    intro x hx ne eq
    rw [adjust,adjust] at eq
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp (hT hx)
    have ej := congrArg (fun b => b % k) eq
    simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt (sm _ ha),Nat.mod_eq_of_lt (sm _ hb)] at ej
    rcases Finset.mem_insert.mp hx with rfl|e
    · exact hj ej
    · apply hg _ e ne
      rw [ej] at eq
      exact Nat.eq_of_mul_eq_mul_left (by omega : k > 0) (Nat.add_right_cancel eq)

lemma choose_weight (S : Finset (Fin n →₀ ℕ)) (hs : S.Nonempty) :
    ∃ (h : Fin n → ℕ) (a : Fin n →₀ ℕ), StrictMono h ∧ a ∈ S ∧
      ∀ b ∈ S, b ≠ a → wt h a < wt h b := by
  obtain ⟨h,hm,hg⟩ := separate S (S ×ˢ S) (by rfl)
  obtain ⟨a,ha,he⟩ := Finset.exists_min_image S (wt h) hs
  exact ⟨h,a,hm,ha,fun b hb hn => lt_of_le_of_ne (he b hb)
    (hg (a,b) (Finset.mem_product.mpr ⟨ha,hb⟩) (Ne.symm hn))⟩
end
end SingleSolve
