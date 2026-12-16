import TensorFrontier.RowNetwork

/-! # The gates of the symmetric interpolation circuit -/
noncomputable section
open Finset Equiv MvPolynomial
open scoped Classical BigOperators
namespace TensorFrontier.Counting

variable {n m : ℕ}


namespace Interp
variable {S : Finset ℚ}

inductive Gate (n : ℕ) (S : Finset ℚ)
  | base (i : Fin n)
  | scaled (t : ↥S) (i : Fin n)
  | shift (t : ↥S) (i : Fin n)
  | product (t : ↥S)
  | weight (t : ↥S)
  | total

open Gate

abbrev Slots (n : ℕ) (S : Finset ℚ) :=
  Fin n ⊕ (↥S × Fin n) ⊕ (↥S × Fin n) ⊕ ↥S ⊕ ↥S ⊕ Unit

def encode : Gate n S ≃ Slots n S where
  toFun
    | base i => .inl i
    | scaled t i => .inr (.inl (t,i))
    | shift t i => .inr (.inr (.inl (t,i)))
    | product t => .inr (.inr (.inr (.inl t)))
    | weight t => .inr (.inr (.inr (.inr (.inl t))))
    | total => .inr (.inr (.inr (.inr (.inr ()))))
  invFun
    | .inl i => base i
    | .inr (.inl (t,i)) => scaled t i
    | .inr (.inr (.inl (t,i))) => shift t i
    | .inr (.inr (.inr (.inl t))) => product t
    | .inr (.inr (.inr (.inr (.inl t)))) => weight t
    | .inr (.inr (.inr (.inr (.inr _)))) => total
  left_inv g := by cases g <;> rfl
  right_inv g := by rcases g with i|⟨t,i⟩|⟨t,i⟩|t|t|u <;> rfl

instance : Fintype (Gate n S) := Fintype.ofEquiv (Slots n S) encode.symm

theorem num_gates (hS : S.card = n+1) :
    Fintype.card (Gate n S) = 2*n^2 + 5*n + 3 := by
  rw [Fintype.card_congr encode]
  simp only [Slots, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_coe, hS, Fintype.card_unit]
  ring

def times : Gate n S → Bool
  | shift .. | total => false
  | _ => true

def cell (i : Fin n) (j : Fin m) : Label n m := .inr (i,j)

def inputs (m : ℕ) (c : ℚ → ℚ) : Gate n S → Finset (Label n m)
  | base i => univ.image (cell i)
  | scaled t _ => {.inl t.val}
  | shift .. => {.inl 1}
  | product _ => ∅
  | weight t => {.inl (c t.val)}
  | total => ∅

def children : Gate n S → Finset (Gate n S)
  | base _ => ∅
  | scaled _ i => {base i}
  | shift t i => {scaled t i}
  | product t => univ.image (shift t)
  | weight t => {product t}
  | total => univ.image weight

def level : Gate n S → ℕ
  | base _ => 0
  | scaled .. => 1
  | shift .. => 2
  | product _ => 3
  | weight _ => 4
  | total => 5

def val (m : ℕ) (c : ℚ → ℚ) : Gate n S → Rect n m
  | base i => row i m
  | scaled t i => row i m * C t.val
  | shift t i => factor i m t.val
  | product t => layer n m t.val
  | weight t => layer n m t.val * C (c t.val)
  | total => comb n m S c

theorem earlier (g h : Gate n S) (hh : h ∈ children g) : level h < level g := by
  cases g <;> simp [children] at hh
  · subst h; simp [level]
  · subst h; simp [level]
  · obtain ⟨i,rfl⟩ := hh
    simp [level]
  · subst h; simp [level]
  · obtain ⟨t,ht,rfl⟩ := hh
    simp [level]

theorem rooted (hs : S.Nonempty) (h : Gate n S) :
    h ≠ total ↔ ∃ g, h ∈ children g := by
  constructor
  · intro hh
    obtain ⟨t,ht⟩ := hs
    cases h with
    | base i => exact ⟨scaled ⟨t,ht⟩ i,by simp [children]⟩
    | scaled t i => exact ⟨shift t i,by simp [children]⟩
    | shift t i => exact ⟨product t,by simp [children]⟩
    | product t => exact ⟨weight t,by simp [children]⟩
    | weight t => exact ⟨total,by simp [children]⟩
    | total => contradiction
  · rintro ⟨g,hg⟩ rfl
    have lt := earlier g _ hg
    cases g <;> simp [level] at lt

theorem cell_inj (i : Fin n) : Function.Injective (cell (m := m) i) :=
  fun _ _ eq => (Prod.mk.inj (Sum.inr.inj eq)).2

theorem shift_inj (t : ↥S) : Function.Injective (shift (n := n) t) :=
  fun _ _ eq => (shift.inj eq).2

theorem weight_inj : Function.Injective (weight (S := S) (n := n)) :=
  fun _ _ eq => weight.inj eq

theorem computes (m : ℕ) (c : ℚ → ℚ) (g : Gate n S) :
    val m c g = if times g then
      (∏ a ∈ inputs m c g, readLabel a) * ∏ h ∈ children g, val m c h
    else (∑ a ∈ inputs m c g, readLabel a) + ∑ h ∈ children g, val m c h := by
  cases g with
  | base i =>
    simp [val,times,inputs,children,prod_image (cell_inj i).injOn,row,cell,readLabel]
  | scaled t i => simp [val,times,inputs,children,readLabel,mul_comm]
  | shift t i => simp [val,times,inputs,children,readLabel,factor]
  | product t =>
    simp [val,times,inputs,children,prod_image (shift_inj t).injOn,layer]
  | weight t => simp [val,times,inputs,children,readLabel,mul_comm]
  | total =>
    simp only [val, times, inputs, children, Bool.false_eq_true, ↓reduceIte, sum_empty,
      zero_add, sum_image weight_inj.injOn, comb]
    exact (sum_attach S (fun t => layer n m t * C (c t))).symm

def network (n m : ℕ) (hs : S.Nonempty) (c : ℚ → ℚ) : Network n m (Gate n S) where
  root := total
  times := times
  inputs := inputs m c
  children := children
  level := level
  earlier := earlier
  rooted := rooted hs
  val := val m c
  computes := computes m c

end Interp
end TensorFrontier.Counting
