import TensorFrontier.Fragments
import TensorFrontier.ZoneConversion

/-! # Closing the last name gives an ordinary reduced pattern -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Sym

open MvPolynomial Pattern
variable {n : ℕ} {F : Type} [Field F] {π ρ : Γ n}
  {S T U : Finset (Name n)} {m : Model} {k b : ℕ}
variable {P : Pattern} {i j : Name n}

namespace Fragment
variable {D H : Fragment n}

variable (u : D.Uses ∅)

theorem inside (e : D.E) (b : Bool) (u : D.Uses ∅) :
    ∃ v : {v : D.V // D.color v = b}, D.tip e b = .inl v.val := by
  cases z : D.tip e b with
  | inr i => exact (notMem_empty _ (u i ⟨e,b,z⟩)).elim
  | inl v => exact ⟨⟨v,by simpa [z] using D.valid e b⟩,rfl⟩

def endAt (b : Bool) (e : D.E) : {v : D.V // D.color v = b} :=
  (inside e b u).choose

theorem tip_eq (e : D.E) (b : Bool) :
    D.tip e b = .inl (endAt u b e).val := (inside e b u).choose_spec

theorem onto (b : Bool) : Function.Surjective (endAt u b) := by
  rintro ⟨v,hv⟩
  obtain ⟨e,t,h⟩ := D.live v
  have tb : t = b := by simpa [h,hv] using (D.valid e t).symm
  subst t
  exact ⟨e,Subtype.ext (Sum.inl.inj ((tip_eq u e b).symm.trans h))⟩

abbrev pattern : Pattern where
  L := {v : D.V // D.color v = false}
  R := {v : D.V // D.color v = true}
  E := D.E
  left := endAt u false
  right := endAt u true
  left_surj := onto u false
  right_surj := onto u true

def value : (pattern u).V → D.V := Sum.elim Subtype.val Subtype.val

theorem value_bijective : Function.Bijective (value u) := by
  constructor
  · rintro (x|y) (z|w) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · have e : x.val = w.val := h
      have := x.property
      rw [e,w.property] at this
      contradiction
    · have e : y.val = z.val := h
      have := y.property
      rw [e,z.property] at this
      contradiction
    · exact congrArg Sum.inr (Subtype.ext h)
  intro v
  cases h : D.color v
  · exact ⟨.inl ⟨v,h⟩,rfl⟩
  · exact ⟨.inr ⟨v,h⟩,rfl⟩

def split : (pattern u).V ≃ D.V := Equiv.ofBijective (value u) (value_bijective u)

theorem pattern_value (a : Assign n) :
    D.term F a = (pattern u).polynomial F n := by
  let _ : DecidableEq ((pattern u).L) := fun a b => Classical.propDecidable (a = b)
  let _ : DecidableEq ((pattern u).R) := fun a b => Classical.propDecidable (a = b)
  let e := (Equiv.arrowCongr (split u).symm (Equiv.refl (Fin n))).trans
    (Equiv.sumArrowEquivProdArrow (pattern u).L (pattern u).R (Fin n))
  rw [term,Pattern.polynomial,Pattern.hom,← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (M := R F n) e _ _ ?_
  intro f
  apply prod_congr rfl
  intro i _
  rw [tip_eq u i false,tip_eq u i true]
  rfl

theorem covers (a : Name n → (pattern u).V) : D.Covers (split u).symm a := by
  rintro v w ⟨e,⟨l,r⟩|⟨l,r⟩⟩
  · have eq : (endAt u false e).val = v := (split u).eq_symm_apply.mp l
    refine ⟨e,false,(tip_eq u e false).trans (congrArg Sum.inl eq),?_⟩
    rw [tip_eq u e (!false)]
    exact ((split u).symm_apply_apply ((pattern u).Rend e)).trans r
  · have eq : (endAt u true e).val = v := (split u).eq_symm_apply.mp r
    refine ⟨e,true,(tip_eq u e true).trans (congrArg Sum.inl eq),?_⟩
    rw [tip_eq u e (!true)]
    exact ((split u).symm_apply_apply ((pattern u).Lend e)).trans l

theorem closed_width (h : D.Bounded m k ∅) : (pattern h.uses).Width m k := by
  apply Plan.width
  let W := pattern h.uses
  cases isEmpty_or_nonempty W.V with
  | inl empty =>
    let _ := empty
    change W.Plan _ _ _
    rw [univ_eq_empty]
    exact .empty _
  | inr ne =>
    let f := (split h.uses).symm
    let a : Name n → W.V := fun _ => ne.some
    have t := h.plan f a f.injective
      (fun i hi => (notMem_empty _ (h.uses i hi)).elim) (covers h.uses a)
    let _ : DecidableEq (pattern h.uses).L := fun a b => Classical.propDecidable (a = b)
    let _ : DecidableEq (pattern h.uses).R := fun a b => Classical.propDecidable (a = b)
    have eq : univ.image f = univ := by
      ext v
      exact iff_of_true (mem_image.mpr ⟨_,mem_univ _,f.apply_symm_apply v⟩) (mem_univ _)
    rwa [eq] at t

end Fragment

end TensorFrontier.Hom.Sym
