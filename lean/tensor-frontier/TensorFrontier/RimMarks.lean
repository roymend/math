import TensorFrontier.RimAvoid

/-!
# Encoding a cut in a cycle with a bipartite matching

Knowing the first bit and the set of changes determines all bits
on a cycle. Mark each crossing matching edge at its endpoint on
shore false. The marks determine the inverse image of the selected
vertices on shore true.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity.Amp

variable {C I U : Type} [Fintype C] [Fintype I] [Fintype U]

def support {T : Type} [Fintype T] (a : T → Bool) := univ.filter (a · = true)

def ones {T : Type} [Fintype T] (a : T → Bool) := ∑ i, (a i).toNat

theorem card_support {T : Type} [Fintype T] (a : T → Bool) :
    (support a).card = ones a := by
  rw [show (support a).card = ∑ _i ∈ support a, (1:ℕ) by simp, support,sum_filter,ones]
  apply sum_congr rfl
  intro i _
  cases a i <;> decide

theorem two_sides {T : Type} [Fintype T] (a : T → Bool) :
    ones a + ones (fun i => !a i) = Fintype.card T := by
  rw [ones,ones,← sum_add_distrib]
  have h (i) : (a i).toNat + (!a i).toNat = 1 := by cases a i <;> rfl
  simp [h]

structure Rim (C I U : Type) where
  root : C ⊕ I
  cycle : Perm (C ⊕ I)
  index : (U × Bool) ≃ I
  single : ∀ g : C ⊕ I → Bool, g root = false → (∀ v, g (cycle v) = g v) →
    ∀ v, g v = false

namespace Rim
variable (R : Rim C I U) (π : Perm U) (a : C ⊕ I → Bool)

def line (b : Bool) (t : U) := a (.inr (R.index (t,b)))

def border (v : C ⊕ I) := xor (a v) (a (R.cycle v))

def miss (t : U) := xor (R.line a false t) (R.line a true (π t))

def fee := ones (R.border a) + ones (R.miss π a)

def marks : (C ⊕ I) ⊕ U → Bool := Sum.elim (R.border a) (R.miss π a)

def record : Code ((C ⊕ I) ⊕ U) := (a R.root, support (R.marks π a))

theorem length : (R.record π a).2.card = R.fee π a := by
  rw [record,card_support,fee,ones,Fintype.sum_sum_type]
  rfl

theorem recover {σ : Perm U} {b : C ⊕ I → Bool}
    (h : R.record π a = R.record σ b) : a = b ∧ R.miss π a = R.miss σ b := by
  have bits : a R.root = b R.root := congrArg Prod.fst h
  have marks_eq (u) : R.marks π a u = R.marks σ b u := by
    have e : support (R.marks π a) = support (R.marks σ b) := congrArg Prod.snd h
    have : u ∈ support (R.marks π a) ↔ u ∈ support (R.marks σ b) := by rw [e]
    apply Bool.eq_iff_iff.mpr
    simpa [support] using this
  refine ⟨?_,funext (fun t => marks_eq (.inr t))⟩
  let g := fun v => xor (a v) (b v)
  have root : g R.root = false := by simp [g,bits]
  have flip (v) : g (R.cycle v) = g v := by
    have hh : R.border a v = R.border b v := marks_eq (.inl v)
    unfold border at hh
    unfold g
    revert hh
    cases a v <;> cases b v <;> cases a (R.cycle v) <;> cases b (R.cycle v) <;> decide
  funext v
  have e := R.single g root flip v
  unfold g at e
  revert e
  cases a v <;> cases b v <;> decide

end Rim

end TensorFrontier.Cubic.Parity.Amp
