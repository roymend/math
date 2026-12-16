import TensorFrontier.Rainbow
import TensorFrontier.Preserve

/-! # Polynomials of ordinary, uncolored uniform hypergraphs -/
noncomputable section
open Finset MvPolynomial OAI OAI.Hierarchy OAI.Computability.VPVNP
open OAI.Computability.BorderVNP
open scoped Classical BigOperators
namespace TensorFrontier.Rainbow
open Robust

variable {k n r : ℕ} {F : Type} [Field F] {S E : Finset (Fin n)} {c : Fin n → Fin k}
  {x y : Word k n}

def variableOf (F : Type) [Field F] (r : ℕ) (E : Finset (Fin n)) :
    MvPolynomial (Slot n r) F :=
  if h : E.card = r then X ⟨E,h⟩ else 0

def term (F : Type) [Field F] (r : ℕ) (S : Finset (Fin n)) :=
  ∏ E ∈ S.powersetCard r, variableOf F r E

def polynomial (k r : ℕ) (w : Finset (Fin n) → F) :=
  ∑ S ∈ (univ : Finset (Fin n)).powersetCard k, C (w S) * term F r S

theorem homogeneous (k r : ℕ) (w : Finset (Fin n) → F) :
    (polynomial k r w).IsHomogeneous (k.choose r) := by
  apply IsHomogeneous.sum
  intro S hs
  have prod := IsHomogeneous.prod (S.powersetCard r) (variableOf F r) (fun _ => 1) (by
    intro E he
    rw [variableOf,dite_eq_left (mem_powersetCard.mp he).2]
    exact isHomogeneous_X F _)
  simpa [term,card_powersetCard,(mem_powersetCard.mp hs).2] using
    (isHomogeneous_C _ (w S)).mul prod

theorem count (k r : ℕ) : Fintype.card (Slot k r) = k.choose r := by
  have eq : univ.filter (fun E : Finset (Fin k) => E.card = r) =
      (univ : Finset (Fin k)).powersetCard r := by ext; simp
  unfold Slot
  rw [Fintype.card_subtype,eq,card_powersetCard,card_univ,Fintype.card_fin]

def choosePoint (c : Fin n → Fin k) (E : Finset (Fin n)) (i : ↥(E.image c)) :=
  (mem_image.mp i.2).choose

theorem chosen (c : Fin n → Fin k) (E : Finset (Fin n)) (i : ↥(E.image c)) :
    choosePoint c E i ∈ E ∧ c (choosePoint c E i) = i.val :=
  (mem_image.mp i.2).choose_spec

def project (F : Type) [Field F] (r : ℕ) (c : Fin n → Fin k) :
    Projection F (Slot n r) (Variable k r n) :=
  fun e => if h : Good c e.val then
    .inl ⟨⟨e.val.image c,(card_image_of_injOn h).trans e.2⟩,choosePoint c e.val⟩
  else .inr 0

theorem collapse (F : Type) [Field F] (hr : 2 ≤ r) (hk : r ≤ k)
    (hs : S.card = k) (bad : ¬Good c S) :
    (project F r c).hom (term F r S) = 0 := by
  unfold Good Set.InjOn at bad
  push Not at bad
  obtain ⟨u,hu,v,hv,eq,ne⟩ := bad
  change u ∈ S at hu
  change v ∈ S at hv
  have sub : ({u,v} : Finset _) ⊆ S := by
    intro z hz
    rcases mem_insert.mp hz with rfl|h
    · exact hu
    · simpa [mem_singleton.mp h] using hv
  obtain ⟨E,both,le,sz⟩ := exists_subsuperset_card_eq sub
    ((card_le_two ..).trans hr) (hk.trans_eq hs.symm)
  have no : ¬Good c E := fun g =>
    ne (g (both (by simp : u ∈ ({u,v} : Finset _)))
      (both (by simp : v ∈ ({u,v} : Finset _))) eq)
  rw [term,map_prod]
  apply prod_eq_zero (mem_powersetCard.mpr ⟨le,sz⟩)
  simp [variableOf,sz,Projection.hom,project,no]

theorem Valid.decode (v : Valid c x) {j : Fin n} (hj : j ∈ vertices x) :
    x (c j) = j := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hj
  rw [v i]

theorem Good.entry (F : Type) [Field F] (g : Good c E) (sz : E.card = r)
    (v : Valid c x) (sub : E ⊆ vertices x) :
    (project F r c).hom (variableOf F r E) =
      X (⟨⟨E.image c,(card_image_of_injOn g).trans sz⟩,restrictTo x _⟩ : Variable k r n) := by
  have eq : choosePoint c E = fun i => x i.val := by
    funext i
    exact (v.decode (sub (chosen c E i).1)).symm.trans (by rw [(chosen c E i).2])
  simp [variableOf,sz,Projection.hom,project,g,eq]
  rfl

end TensorFrontier.Rainbow
