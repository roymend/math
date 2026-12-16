import TensorFrontier.SlotLinear

/-!
# Counting inputs across a degree-component border

A circuit of s gates reads at most 2s+1 distinct variables. For each
required variable choose one nonzero coefficient that uses it. The
product of those coefficients is a single separating polynomial.
-/
noncomputable section
open Finset MvPolynomial OAI OAI.Hierarchy OAI.Computability.VPVNP
open OAI.Computability.BorderVNP ABPFirstCut
open scoped Classical BigOperators
namespace TensorFrontier.Robust

variable {k q n s t d r c L W Q : ℕ} {F K I H σ : Type} [Field F] [Field K]

namespace Inputs
variable [DecidableEq σ]

def extra (x : Ref K σ n) : Finset σ :=
  match x with
  | .const _ => ∅
  | .gate _ => ∅
  | .var i => {i}

omit [Field K] [DecidableEq σ] in
theorem one (x : Ref K σ n) : (extra x).card ≤ 1 := by cases x <;> simp [extra]

theorem read (x : Ref K σ n) (G : Fin n → MvPolynomial σ K)
    {S : Finset σ} (sub : ∀ i, (G i).vars ⊆ S) : (x.read C X G).vars ⊆ S ∪ extra x := by
  cases x with
  | var i => simp [Ref.read,extra]
  | gate i => exact (sub i).trans subset_union_left
  | const a => simp [Ref.read]

theorem used (g : Program K σ n) :
    ∃ S : Finset σ, S.card ≤ 2*n ∧ ∀ i, (g.run C X i).vars ⊆ S := by
  induction g with
  | nil => exact ⟨∅,by simp,fun i => Fin.elim0 i⟩
  | @snoc n g op x y ih =>
    obtain ⟨S,le,sub⟩ := ih
    let U := S ∪ extra x ∪ extra y
    refine ⟨U,?_,?_⟩
    · apply (card_union_le ..).trans
      have h := card_union_le S (extra x)
      have l := one x
      have r := one y
      omega
    have old : S ⊆ U := subset_union_left.trans subset_union_left
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have l := (read x _ sub).trans (show S ∪ extra x ⊆ U from subset_union_left)
      have r := (read y _ sub).trans (show S ∪ extra y ⊆ U from union_subset old subset_union_right)
      simp only [Program.run,Fin.lastCases_last]
      cases op
      · exact (vars_add_subset ..).trans (union_subset l r)
      · exact (vars_sub_subset _).trans (union_subset l r)
      · exact (vars_mul ..).trans (union_subset l r)
    simpa only [Program.run,Fin.lastCases_castSucc] using (sub j).trans old

theorem exact_bound {p : MvPolynomial σ K} (small : circuitSize p ≤ s) :
    p.vars.card ≤ 2*s+1 := by
  obtain ⟨n,le,⟨g,x⟩,rfl⟩ := circuitSize_le_iff.mp small
  obtain ⟨S,size,sub⟩ := used g
  apply (card_le_card (read x _ sub)).trans
  exact (card_union_le ..).trans (Nat.add_le_add (size.trans (Nat.mul_le_mul_left _ le)) (one _))

omit [DecidableEq σ] in
theorem border_bound {J : Type} [Fintype J] (v : J ↪ σ) (m : J → DegreeMonomial σ d)
    (active : ∀ i, v i ∈ (m i).val.support) (p : MvPolynomial σ K)
    (live : ∀ i, coeffVector d p (m i) ≠ 0)
    (small : coeffVector d p ∈ degreeModelClosure (fun u f => circuitSize f ≤ u) d s) :
    Fintype.card J ≤ 2*s+1 := by
  by_contra bad
  have vanish := small (∏ i, X (m i)) (by
    rintro _ ⟨f,hf,rfl⟩
    rw [map_prod]
    simp only [eval_X]
    by_contra nonzero
    have sub : ∀ i, v i ∈ f.vars := by
      intro i
      exact (mem_vars_iff_mem_support _).mpr ⟨_,mem_support_iff.mpr
        ((prod_ne_zero_iff.mp nonzero) i (mem_univ _)),active i⟩
    exact bad ((Fintype.card_le_of_injective (fun i => (⟨v i,sub i⟩ : ↥f.vars))
      (fun _ _ e => v.injective (congrArg Subtype.val e))).trans
        ((Fintype.card_coe _).le.trans (exact_bound hf))))
  simp only [map_prod,eval_X] at vanish
  exact (prod_ne_zero_iff.mpr (fun i _ => live i)) vanish

end Inputs

end TensorFrontier.Robust
