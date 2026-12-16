import TensorFrontier.Uncolored

/-!
# From vertex-and-edge variables to edge variables only

The vertex variables are sent to one. The upper triangular entries
map to the ordinary unordered edge variables, with no orientation factor.
-/
noncomputable section
open Finset MvPolynomial OAI OAI.Hierarchy OAI.Computability.VPVNP
open OAI.Computability.BorderVNP
open scoped Classical BigOperators
namespace TensorFrontier.Rainbow
open Robust

variable {k n r : ℕ} {F : Type} [Field F] {S E : Finset (Fin n)} {c : Fin n → Fin k}
  {x y : Word k n}

def asSet (p : Fin n × Fin n) := ({p.1,p.2} : Finset (Fin n))

theorem pair_image (S : Finset (Fin n)) :
    Set.InjOn (asSet (n := n)) ↑(Clique.pairs S) ∧ (Clique.pairs S).image asSet = S.powersetCard 2 := by
  have inj : Set.InjOn (asSet (n := n)) ↑(Clique.pairs S) := by
    rintro ⟨a,b⟩ h ⟨u,v⟩ h' eq
    have lt : a < b := (Clique.mem_pairs.mp h).2.2
    have lt' : u < v := (Clique.mem_pairs.mp h').2.2
    have l : a = u ∨ a = v := by
      have t : a ∈ asSet (u,v) := eq ▸ (show a ∈ asSet (a,b) by simp [asSet])
      simpa [asSet] using t
    have r : b = u ∨ b = v := by
      have t : b ∈ asSet (u,v) := eq ▸ (show b ∈ asSet (a,b) by simp [asSet])
      simpa [asSet] using t
    exact Prod.ext (by change a = u; omega) (by change b = v; omega)
  refine ⟨inj,eq_of_subset_of_card_le ?_ ?_⟩
  · intro a ha
    obtain ⟨⟨u,v⟩,p,rfl⟩ := mem_image.mp ha
    obtain ⟨hu,hv,hlt⟩ := Clique.mem_pairs.mp p
    apply mem_powersetCard.mpr
    refine ⟨?_,by simp [asSet,hlt.ne]⟩
    intro t ht
    simp [asSet] at ht
    rcases ht with rfl|rfl <;> assumption
  · rw [card_powersetCard,card_image_of_injOn inj,Clique.pair_count]

def forget (F : Type) [Field F] (n : ℕ) : Projection F (Clique.Var n) (Slot n 2)
  | .inl _ => .inr 1
  | .inr p => if h : (asSet p).card = 2 then .inl ⟨asSet p,h⟩ else .inr 0

theorem forget_eq (k : ℕ) (w : Finset (Fin n) → F) :
    (forget F n).hom (Clique.weighted k w) = polynomial k 2 w := by
  have read (p : Fin n × Fin n) :
      (forget F n).hom (X (.inr p)) = variableOf F 2 (asSet p) := by
    by_cases h : (asSet p).card = 2 <;> simp [Projection.hom,forget,variableOf,h]
  have vert (i : Fin n) : (forget F n).hom (X (.inl i)) = 1 := by
    simp [Projection.hom,forget]
  rw [Clique.weighted,polynomial,map_sum]
  apply sum_congr rfl
  intro S _
  have coeff : (forget F n).hom (C (w S)) = C (w S) := by simp [Projection.hom]
  obtain ⟨inj,pairs⟩ := pair_image S
  simp only [Clique.term,map_mul,map_prod,coeff,read,vert,prod_const_one,one_mul,
    term,← pairs,prod_image inj]

end TensorFrontier.Rainbow
