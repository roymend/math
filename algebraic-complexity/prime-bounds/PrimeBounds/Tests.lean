import PrimeBounds.Live
/-!
# Passing and failing the order test
-/
noncomputable section
open scoped Classical BigOperators
namespace PrimeBounds
namespace Path
open Circuit.Solve
variable {k : ℕ}

variable {P : Finset (Slot k)}

def Legal : Cut (Slot k) → Prop
  | .pair i j => i ≠ j
  | .single P (.inl i) => A i ∉ P ∧ mass (front P) + delta i ≠ 0 ∧
      (total (mass (front P) + delta i) = -2 ∨ total (mass (front P) + delta i) = 0 ∨
        total (mass (front P) + delta i) = 2)
  | .single _ (.inr _) => False
  | .split P => total (mass (front P)) = -5

def Continues (P : Finset (Slot k)) (a : Slot k) : Prop :=
  Live (insert a P) ∧ ∀ t < 2*k+1,
    insert a P = past (order k) (t+1) → P = past (order k) t ∧ (order k a).val = t

theorem Live.test_A (h : Live P) (i : Vertex k) (hi : A i ∉ P) :
    Legal (.single P (A i)) ∨ Continues P (A i) := by
  by_cases e : mass (front P) + delta i = 0
  · have eq := h.correct hi e
    exact .inr ⟨by rw [eq,pre_insert]; exact .afterA _,pass eq⟩
  left
  refine ⟨hi,e,?_⟩
  rw [total_add,total_delta]
  have := h.level
  omega

theorem found_A {j : Edge k} {t : ℕ} (he : P = past (order k) t) (hj : B j ∈ P) :
    A j.castSucc ∈ P := by
  rw [he,mem_past,numB] at hj
  rw [he,mem_past,numA,Fin.val_castSucc]
  omega

theorem Live.test_B (h : Live P) (l : Edge k) (hl : B l ∉ P) :
    Legal (.split (insert (B l) P)) ∨ Continues P (B l) := by
  by_cases he : total (mass (front P)) = -3
  · left
    change total _ = -5
    rw [mass_more hl,mass_B,total_add,he]
    norm_num
  right
  cases h with
  | start =>
    refine ⟨.early l,?_⟩
    intro t _ e
    have hm := found_A (j:=l) e (Finset.mem_insert_self ..)
    simp at hm
  | early j =>
    rw [mass_more (by simp),mass_start,mass_B] at he
    norm_num at he
  | afterA r =>
    have hle : r.val ≤ l.val := by simpa using hl
    refine ⟨.one r l hle,?_⟩
    intro t ht e
    have hm := found_A (j:=l) e (Finset.mem_insert_self ..)
    simp at hm
    have eq : r = l.castSucc := Fin.ext (le_antisymm hle hm)
    subst r
    exact pass (a:=B l) (P:=post l.castSucc) rfl t ht e
  | one r j hj =>
    have ne : l ≠ j := by intro e; subst j; simp at hl
    have hle : r.val ≤ l.val := by simpa [ne] using hl
    refine ⟨.two r j l hj hle ne,?_⟩
    intro t _ e
    have h₁ := found_A (j:=l) e (by simp)
    have h₂ := found_A (j:=j) e (by simp)
    simp at h₁ h₂
    exact (ne (Fin.ext (by omega))).elim
  | two r j m hj hm ne =>
    rw [mass_more (by simp [ne,hm.not_gt]),mass_more (by simp [hj.not_gt]),mass_post,
      mass_B,mass_B] at he
    norm_num at he

end Path
end PrimeBounds
