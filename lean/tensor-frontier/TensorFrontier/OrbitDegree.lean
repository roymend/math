import TensorFrontier.BooleanOrbit
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! # Homogeneity and the number of ones in the matrix -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj.Saturated

open MvPolynomial
variable {X Y F : Type} [Fintype X] [Fintype Y] [Field F]
  (M : X → Y → Bool)

def degree := score univ M

theorem degree_le : degree M ≤ cells X Y := card_le_univ _

theorem degree_perm (p : Shuffle X Y) : degree (permuted M p) = degree M := by
  apply card_bij' (fun z _ => (p.1 z.1,p.2 z.2)) (fun z _ => (p.1.symm z.1,p.2.symm z.2))
  · exact fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
  · rintro ⟨x,y⟩ h
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simpa [permuted] using (mem_filter.mp h).2
  · intro z _
    simp
  · intro z _
    simp

theorem mono_degree :
    (term M MvPolynomial.X : MvPolynomial (X × Y) F).IsHomogeneous (degree M) := by
  rw [term,← prod_filter]
  simpa [degree,score] using IsHomogeneous.prod
    (univ.filter (fun z : X × Y => M z.1 z.2 = true)) MvPolynomial.X (fun _ => 1)
    (fun _ _ => isHomogeneous_X F _)

theorem homogeneous (c : F) :
    (C c * polynomial M F).IsHomogeneous (degree M) := by
  have h : (polynomial M F).IsHomogeneous (degree M) := by
    apply IsHomogeneous.sum
    intro p _
    rw [← degree_perm M p]
    exact mono_degree _
  simpa only [zero_add] using (isHomogeneous_C _ c).mul h

end TensorFrontier.Hom.Inj.Saturated
