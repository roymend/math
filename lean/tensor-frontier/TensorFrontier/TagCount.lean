import TensorFrontier.TagPolynomial
import TensorFrontier.TagMatch

/-! # Reading a tag monomial with positive integral multiplicity -/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom

open Net
namespace Kit
variable (D : Kit)
open MvPolynomial
variable {K T : Type} [Field K] [Fintype T] {G : T → Pattern} {k : ℕ}

variable {P : Pattern}

def signature (x : P.V → D.Base) (z : P.V → Fin D.extra) : D.Tags →₀ ℕ :=
  ∑ e, Finsupp.single (D.tag x z e) 1

theorem signature_tally (x : P.V → D.Base) (z : P.V → Fin D.extra) (q : D.Tags) :
    D.signature x z q = tally (D.tag x z) q := by
  rw [signature,Finsupp.finsetSum_apply,tally_filter,card_filter]
  simp only [Finsupp.single_apply]
  apply sum_congr rfl
  intro i _
  by_cases e : D.tag x z i = q <;> simp [e]

theorem tag_coeff (x : P.V → D.Base) (z : P.V → Fin D.extra) (t : D.Tags →₀ ℕ) :
    (D.tagProduct K x z).coeff t = if D.signature x z = t then 1 else 0 := by
  have eq : D.tagProduct K x z = monomial (D.signature x z) 1 := by
    rw [signature,monomial_sum_one]
    rfl
  rw [eq,coeff_monomial]

def witnesses (x : P.V → D.Base) (t : D.Tags →₀ ℕ) :=
  univ.filter fun z => D.signature x z = t

omit [Fintype T] in
theorem contribution_coeff (c : T → K) (p : D.Pool G k) (t : D.Tags →₀ ℕ) :
    (D.contribution c p).coeff t =
      c p.1 * ((D.mult p * (D.witnesses p.2.val.1 t).card : ℕ) : K) := by
  rw [contribution,coeff_C_mul,tagSum,coeff_sum,Nat.cast_mul,mul_assoc,witnesses,card_filter,
    Nat.cast_sum]
  simp only [D.tag_coeff,apply_ite,Nat.cast_one,Nat.cast_zero]

def Maximal (S : Net) (G : T → Pattern) (B : ℕ) (i : T) : Prop :=
  ∀ j, Eligible S (G j) B → (G i).l ≤ (G j).l → (G i).r ≤ (G j).r →
    (G j).l ≤ (G i).l ∧ (G j).r ≤ (G i).r

omit [Fintype T] in
theorem identify {i : T} {B : ℕ} (hG : Reduced G) (hm : Maximal D.S G B i)
    (x : (G i).V → D.Base) (z : (G i).V → Fin D.extra)
    (hl : Function.Injective (fun j => x (.inl j)))
    (hr : Function.Injective (fun j => x (.inr j))) (hk : k ≤ B) (p : D.Pool G k)
    (h : (D.witnesses p.2.val.1 (D.signature x z)).Nonempty) : i = p.1 := by
  obtain ⟨y,hy⟩ := h
  have e := (mem_filter.mp hy).2
  have eq : tally (D.tag x z) = tally (D.tag p.2.val.1 y) := by
    funext q
    rw [← D.signature_tally,← D.signature_tally,e]
  obtain ⟨le,re,iso⟩ := Pattern.compare
    (G := G i) (H := G p.1)
    (x := fun j => (x (.inl j),z (.inl j))) (y := fun j => (x (.inr j),z (.inr j)))
    (x' := fun j => (p.2.val.1 (.inl j),y (.inl j)))
    (y' := fun j => (p.2.val.1 (.inr j),y (.inr j)))
    (fun _ _ he => hl (congrArg Prod.fst he)) (fun _ _ he => hr (congrArg Prod.fst he)) eq
  obtain ⟨l,r⟩ := hm p.1 (D.eligible p hk) le re
  exact hG _ _ (iso l r)

end Kit
end TensorFrontier.Hom
