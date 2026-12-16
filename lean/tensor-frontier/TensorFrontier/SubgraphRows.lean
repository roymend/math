import TensorFrontier.LogicalCover
import TensorFrontier.Quadratic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Group.Action.Prod

/-!
# Subgraph polynomials on formal variables

The automorphism normalization is exactly the multiplicity of every
distinct choice of half the rows, provided there is at least one
column. Empty matrices are handled separately.
-/
noncomputable section
open Finset Equiv MvPolynomial
open scoped Classical BigOperators
namespace TensorFrontier.Counting

variable {n m : ℕ}

abbrev Cell (n m : ℕ) := Fin n × Fin m
abbrev Rect (n m : ℕ) := MvPolynomial (Cell n m) ℚ
abbrev Moves (n m : ℕ) := Perm (Fin n) × Perm (Fin m)

def formal (G : Graph n m) : Rect n m :=
  C ((autOrder G:ℚ)⁻¹) * ∑ σ : Perm (Fin n), ∑ τ : Perm (Fin m),
    ∏ i, ∏ j, if G i j then X (σ i,τ j) else 1

theorem eval_formal (G : Graph n m) (a : Table n m) :
    eval (Function.uncurry a) (formal G) = subgraph G a := by
  simp [formal,subgraph,apply_ite (eval (Function.uncurry a))]

def rows (n : ℕ) := univ.filter (fun i : Fin n => i.val < n/2)

theorem row_size (n : ℕ) : (rows n).card = n/2 := by
  rw [← card_fin (n/2)]
  symm
  refine card_bij (fun i _ => (⟨i.val,by omega⟩ : Fin n)) ?_ ?_ ?_
  · intro i _
    exact mem_filter.mpr ⟨mem_univ _,i.isLt⟩
  · intro i _ j _ h
    exact Fin.ext (congrArg (@Fin.val n) h)
  · intro i hi
    exact ⟨⟨i.val,(mem_filter.mp hi).2⟩,mem_univ _,rfl⟩

def selection (p : Moves n m) := (rows n).image p.1

theorem selection_size (p : Moves n m) : (selection p).card = n/2 := by
  rw [selection,card_image_of_injective _ p.1.injective,row_size]

theorem image_iff (σ : Perm (Fin n)) (A B : Finset (Fin n)) :
    A.image σ = B ↔ ∀ i, i ∈ A ↔ σ i ∈ B := by
  constructor
  · rintro rfl i
    simp [σ.injective.eq_iff]
  · intro h
    ext i
    obtain ⟨i,rfl⟩ := σ.surjective i
    simp [σ.injective.eq_iff,h i]

theorem image_exists (A B : Finset (Fin n)) (eq : A.card = B.card) :
    ∃ σ : Perm (Fin n), A.image σ = B := by
  let χ (S : Finset (Fin n)) (i : Fin n) := decide (i ∈ S)
  have counts (S : Finset (Fin n)) (b : Bool) :
      occurrences (χ S) b = if b then S.card else n-S.card := by
    have left : univ.filter (fun i => χ S i = true) = S := by ext; simp [χ]
    have right : univ.filter (fun i => χ S i = false) = Sᶜ := by ext; simp [χ]
    rw [occurrences,← card_filter]
    cases b <;> simp [left,right,card_compl]
  obtain ⟨σ,hσ⟩ := perm_of_occurrences (χ A) (χ B) (fun b => by rw [counts,counts,eq])
  exact ⟨σ,(image_iff ..).mpr fun i => by simpa [χ] using hσ i⟩

theorem automorphisms (hm : 0 < m) :
    autOrder (half n m) = (univ.filter (fun p : Moves n m => selection p = rows n)).card := by
  rw [autOrder,card_filter,Fintype.sum_prod_type]
  refine sum_congr rfl fun σ _ => sum_congr rfl fun τ _ => ?_
  apply if_congr _ rfl rfl
  rw [selection,image_iff]
  constructor
  · intro h i
    simpa [rows,half] using h i ⟨0,hm⟩
  · intro h i j
    simpa [rows,half] using h i

theorem multiplicity (hm : 0 < m) (A : Finset (Fin n)) (ha : A.card = n/2) :
    (univ.filter (fun p : Moves n m => selection p = A)).card = autOrder (half n m) := by
  obtain ⟨σ,eq⟩ := image_exists (rows n) A ((row_size n).trans ha.symm)
  rw [automorphisms hm,card_filter,card_filter]
  symm
  refine sum_equiv (Equiv.mulLeft (σ,(1 : Perm (Fin m)))) (by simp) fun p _ => ?_
  have h : selection ((σ,(1 : Perm (Fin m))) * p) = (selection p).image σ := by
    rw [selection,selection,image_image]
    rfl
  change _ = if selection ((σ,(1 : Perm (Fin m))) * p) = A then _ else _
  simp only [h,← eq,(image_injective σ.injective).eq_iff]

end TensorFrontier.Counting
