import TensorFrontier.CliqueTree

/-! # Evaluating the verifier and specializing the weight to the clique size -/
noncomputable section
open Finset MvPolynomial OAI OAI.Hierarchy OAI.Computability.VPVNP
open scoped Classical BigOperators
namespace TensorFrontier.Clique
variable {F : Type} [Field F] {n k d q : ℕ}
  {S T : Finset (Fin n)} {i j : Fin n}
open Param PolynomiallyBounded
variable {t : ℕ}

theorem verify_term (F : Type) [Field F] (S : Finset (Fin n)) :
    aeval (bits F (Var n) S) (verifier F n) = term F S := by
  have sub : pairs S ⊆ pairs (univ : Finset (Fin n)) := fun z hz =>
    mem_pairs.mpr ⟨mem_univ _,mem_univ _,(mem_pairs.mp hz).2.2⟩
  rw [verifier,term,map_mul,map_prod,map_prod]
  congr 1
  · rw [← prod_subset (subset_univ S)]
    · exact prod_congr rfl fun i hi => by simp [vertex,bits,hi]
    · exact fun i _ no => by simp [vertex,bits,no]
  · rw [← prod_subset sub]
    · apply prod_congr rfl
      intro z hz
      obtain ⟨l,r,_⟩ := mem_pairs.mp hz
      simp [edge,bits,l,r]
    · intro z hz no
      have h := (mem_pairs.mp hz).2.2
      by_cases l : z.1 ∈ S
      · have r : z.2 ∉ S := fun r => no (mem_pairs.mpr ⟨l,r,h⟩)
        simp [edge,bits,r]
      · simp [edge,bits,l]

abbrev family (F : Type) [Field F] : Family F := (test F).asFamily

theorem family_value (F : Type) [Field F] (n k : ℕ) :
    (family F).value n k = poly F n k := by
  rw [sum_eq]
  change (∑ S ∈ (univ : Finset (Fin n)).powersetCard k,
    aeval (bits F (Var n) S) (verifier F n)) = _
  exact sum_congr rfl (fun S _ => verify_term F S)

theorem member (F : Type) [Field F] : family F ∈ VW F 1 :=
  ⟨test F,identity_sub _⟩

theorem member_deg (F : Type) [Field F] : family F ∈ VWdeg F 1 := by
  have i := PolynomiallyBounded.id
  exact ⟨member F,_,deg,(i.add (i.mul i)).of_le (all_degree F),
    fun n k => (by_degree F n k).trans (family_value F n k).symm⟩

end TensorFrontier.Clique
