import PrimeBounds.Stopping
/-!
# The alternating word with k+1 A matrices and k B matrices
-/
noncomputable section
open scoped Classical BigOperators
namespace PrimeBounds
namespace Path
open Circuit.Solve
variable {k : ℕ}

abbrev Vertex (k : ℕ) := Fin (k+1)
abbrev Edge (k : ℕ) := Fin k
abbrev Slot (k : ℕ) := Vertex k ⊕ Edge k
abbrev End (k : ℕ) := Leg (Slot k)

def A (i : Vertex k) : Slot k := .inl i
def B (j : Edge k) : Slot k := .inr j
def number : Slot k → Fin (2*k+1)
  | .inl i => ⟨2*i.val,by omega⟩
  | .inr j => ⟨2*j.val+1,by omega⟩

theorem number_inj : Function.Injective (number (k:=k)) := by
  rintro (i|i) (j|j) he <;> replace he := congrArg Fin.val he <;>
    simp only [number,Sum.inl.injEq,Sum.inr.injEq,Fin.ext_iff] at he ⊢ <;> omega

def order (k : ℕ) : Slot k ≃ Fin (2*k+1) := Equiv.ofBijective number (by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  exact ⟨number_inj,by simp [Slot,Vertex,Edge]; omega⟩)

@[simp] theorem numA (i : Vertex k) : (order k (A i)).val = 2*i.val := rfl
@[simp] theorem numB (j : Edge k) : (order k (B j)).val = 2*j.val+1 := rfl

def pre (i : Vertex k) := past (order k) (2*i.val)
def post (i : Vertex k) := past (order k) (2*i.val+1)

@[simp] theorem pre_zero : pre (0 : Vertex k) = ∅ := by ext; simp [pre]
@[simp] theorem post_last : post (Fin.last k) = Finset.univ := past_all _

theorem past_succ (i : Slot k) : insert i (past (order k) (order k i).val) =
    past (order k) ((order k i).val+1) := by
  ext j
  rw [Finset.mem_insert,mem_past,mem_past,
    show j = i ↔ (order k j).val = (order k i).val from
      ⟨by rintro rfl; rfl,unique_step _⟩]
  omega

theorem pre_insert (i : Vertex k) : insert (A i) (pre i) = post i := past_succ (A i)
theorem post_insert (j : Edge k) :
    insert (B j) (post j.castSucc) = pre j.succ := by
  have h := past_succ (B j)
  simp only [numB] at h
  unfold pre post
  simp only [Fin.val_castSucc, Fin.val_succ, h]
  congr 1

@[simp] theorem A_post (a i : Vertex k) : A a ∈ post i ↔ a.val ≤ i.val := by
  simp [post]
@[simp] theorem B_post (j : Edge k) (i : Vertex k) : B j ∈ post i ↔ j.val < i.val := by
  simp [post]
@[simp] theorem not_A_pre (i : Vertex k) : A i ∉ pre i := by simp [pre]

theorem pass {P : Finset (Slot k)} {a : Slot k} (h : P = past (order k) (order k a).val) :
    ∀ t < 2*k+1, insert a P = past (order k) (t+1) → P = past (order k) t ∧
      (order k a).val = t := by
  subst P
  rw [past_succ]
  intro t ht he
  have hi : a ∈ past (order k) (t+1) := he ▸ (by simp : a ∈ past (order k) ((order k a).val+1))
  obtain ⟨b,hb⟩ := at_step (order k) ht
  have hj : b ∈ past (order k) ((order k a).val+1) := by rw [he]; simp [hb]
  simp at hi hj
  have e : (order k a).val = t := by omega
  rw [e]
  simp

end Path
end PrimeBounds
