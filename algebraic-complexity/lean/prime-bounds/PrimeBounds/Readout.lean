import PrimeBounds.Strip
/-! # Reading a path on the visible blocks -/
noncomputable section
open scoped Classical BigOperators
open MvPolynomial
namespace PrimeBounds
namespace Circuit
variable {K I F : Type} [Field K] [Field F]

namespace Solve
open Circuit

variable {N : Type} [Fintype N] [DecidableEq N]

open Solve.Flag
variable {J : Type} [LinearOrder J]
variable {L : Type} {d : ℕ}

variable [Fintype J] (σ : J ≃ Fin d)

def rest (b : ℕ) := Finset.univ.filter (fun i : J => b ≤ (σ i).val)
def past (b : ℕ) := Finset.univ.filter (fun i : J => (σ i).val < b)

omit [LinearOrder J] in
@[simp] theorem mem_rest (b : ℕ) (i : J) : i ∈ rest σ b ↔ b ≤ (σ i).val := by simp [rest]

omit [LinearOrder J] in
@[simp] theorem mem_past (b : ℕ) (i : J) : i ∈ past σ b ↔ (σ i).val < b := by simp [past]

omit [LinearOrder J] in
@[simp] theorem rest_empty : rest σ d = ∅ := by ext i; simp

omit [LinearOrder J] in
@[simp] theorem rest_all : rest σ 0 = Finset.univ := by ext i; simp

omit [LinearOrder J] [Fintype J] in
theorem at_step {b : ℕ} (hb : b < d) : ∃ i : J, (σ i).val = b :=
  ⟨σ.symm ⟨b,hb⟩,by simp⟩

omit [LinearOrder J] [Fintype J] in
theorem unique_step {i j : J} (h : (σ i).val = (σ j).val) : i = j :=
  σ.injective (Fin.ext h)

theorem rest_step (i : J) : (rest σ (σ i).val).erase i = rest σ ((σ i).val+1) := by
  ext j
  rw [Finset.mem_erase,mem_rest,mem_rest]
  have : j = i ↔ (σ j).val = (σ i).val := ⟨by rintro rfl; rfl,unique_step σ⟩
  rw [ne_eq,this]
  omega

variable {σ} {A : J → Block K N} {x : N → FieldOf K N} {u : Strip N L d} {r : Row J L}

def rowAt (u : Strip N L d) (σ : J ≃ Fin d) (r : Row J L) (b : Fin (d+1)) :=
  u.atBlock b (r (leftEnd σ b.val))

theorem Chain.read_step (h : Chain u σ r A) (hx : Solves x) (i : J) :
    core A x (rest σ (σ i).val) (rowAt u σ r (σ i).castSucc) (last u r) =
    -(if r (leftEnd σ (σ i).val) = r (rightEnd σ (σ i).val) then
      core A x (rest σ ((σ i).val+1)) (rowAt u σ r (σ i).succ) (last u r) else 0) := by
  have hi : i ∈ rest σ (σ i).val := by simp
  rw [h.step hx ⟨i,hi⟩ (rowAt u σ r (σ i).castSucc) (u.nt _ _),Finset.sum_eq_single_of_mem i hi]
  · have e : rowAt u σ r (σ i).castSucc = headAt u σ r i ↔
        r (leftEnd σ (σ i).val) = r (rightEnd σ (σ i).val) := by
      rw [right_here]
      refine ⟨fun he => (u.inj he).2,fun he => ?_⟩
      simp [rowAt,headAt,he]
    have f : rowAt u σ r (σ i).succ = tailAt u σ r i := by
      simp [rowAt,tailAt]
    simp only [rest_step,e,f]
  · intro j _ ne
    rw [ite_eq_right]
    intro he
    exact ne (unique_step σ (congrArg (@Fin.val (d+1)) (u.inj he).1.symm))

theorem Chain.read (h : Chain u σ r A) (hx : Solves x) (b : ℕ) (hb : b ≤ d) :
    core A x (rest σ b) (rowAt u σ r ⟨b,by omega⟩) (last u r) =
    (-1)^(d-b) * (if trail σ r b then 1 else 0) := by
  induction hb using Nat.decreasingInduction with
  | self =>
    have e : rowAt u σ r ⟨d,by omega⟩ = last u r ↔ r (leftEnd σ d) = r (terminal J) :=
      ⟨fun he => (u.inj he).2,fun he => congrArg (u.atBlock (Fin.last d)) he⟩
    simp only [rest_empty,core_empty A hx,Matrix.one_apply,e,trail_last,Nat.sub_self,pow_zero,one_mul]
  | of_succ b hb ih =>
    obtain ⟨i,rfl⟩ := at_step σ hb
    change core A x _ (rowAt u σ r (σ i).succ) _ = _ at ih
    change core A x _ (rowAt u σ r (σ i).castSucc) _ = _
    rw [h.read_step hx i,ih,show d - (σ i).val = d - ((σ i).val+1)+1 by omega,pow_succ]
    simp only [trail_next σ r hb]
    split_ifs <;> first | ring1 | grind

theorem Chain.result (h : Chain u σ r A) (hx : Solves x) :
    core A x Finset.univ (first u r) (last u r) = (-1)^d * word σ (Over K N) r := by
  have hh := h.read hx 0 (Nat.zero_le _)
  rw [rest_all,Nat.sub_zero] at hh
  exact hh

end Solve
end Circuit
end PrimeBounds
