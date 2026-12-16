import TensorFrontier.RigidSymmetry

/-!
# Direct formulations of the questions on p. 14 of arXiv:2601.09343

The middle question asks for the analogue of Corollary 3.6. The last
bullet prints Ω(1). There is a literal example even at exactly n
vertices. The unbounded version is a different assertion.
-/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom


open OAI.Computability.VPVNP
variable {F : Type} [Field F] [CharZero F]

theorem Single.symmetry (flats : Flats F) (P : ℕ → Pattern) (m : Model)
    (dp : PolynomiallyBounded (fun n => (P n).deg)) :
    (Sym.RigidSymmetric m (fun n => (P n).polynomial F n) ↔ Single.Exact F P m) ∧
    (Sym.RigidSymmetric m (fun n => (P n).polynomial F n) ↔ Single.Border F P m) := by
  have a := Single.classification flats m dp
  have h := Single.rigid F P m
  exact ⟨h.trans a.1.symm,h.trans a.2.symm⟩

namespace Outlook
open Pattern

def star (t : ℕ) : Pattern where
  L := Unit
  R := Fin (t+1)
  E := Fin (t+1)
  left _ := ()
  right := id
  left_surj := fun _ => ⟨0,rfl⟩
  right_surj := Function.surjective_id

def blank : Pattern where
  L := Empty
  R := Empty
  E := Empty
  left := id
  right := id
  left_surj := Function.surjective_id
  right_surj := Function.surjective_id

def family (n : ℕ) : Pattern := if 2 ≤ n then star (n-2) else blank

theorem star_one (t : ℕ) : (star t).Width .circuit 1 := by
  let x : (star t).V := .inl ()
  have leaves (U : Finset (star t).V) (no : x ∉ U) : (star t).Plan .circuit 1 U := by
    induction U using Finset.induction_on with
    | empty => exact .empty _
    | @insert v U hv ih =>
      have b : boundary (insert v U) ⊆ {x} := by
        intro y hy
        obtain ⟨_,z,hz,e,adj⟩ := boundary_iff.mp hy
        rcases adj with ⟨rfl,_⟩|⟨rfl,_⟩
        · exact mem_singleton_self _
        · exact (no hz).elim
      exact .remove hv (by simp) (fun _ => (card_le_card b).trans (card_singleton _).le)
        (ih (fun h => no (mem_insert_of_mem h)))
  have e : (star t).Plan .circuit 1 (insert x (univ.erase x)) :=
    .remove (notMem_erase _ _) (by simp) (by simp [boundary]) (leaves _ (notMem_erase _ _))
  rw [insert_erase (mem_univ _)] at e
  exact e.width

theorem star_nonzero (t : ℕ) : ¬(star t).Width .circuit 0 := by
  rintro ⟨B,h⟩
  obtain ⟨i,l,r⟩ := B.edge_cover (show Fin (t+1) from 0)
  have ne : (star t).graph.left (0 : Fin (t+1)) ≠
      (star t).graph.right (0 : Fin (t+1)) := (star t).graph.loopless _
  exact Nat.lt_irrefl 1 ((one_lt_card.mpr ⟨_,l,_,r,ne⟩).trans_le (h i))

theorem small (n : ℕ) : (family n).Width .circuit 1 := by
  unfold family
  split
  · exact star_one _
  · exact (blank.trivialWidth _).larger (by rw [Pattern.vertices]; change Fintype.card Empty + Fintype.card Empty ≤ 1; simp)

theorem fits (F : Type) [Field F] : (Single.list F family).Total := by
  intro n i
  change (family n).l + (family n).r ≤ n
  unfold family
  split
  · change Fintype.card Unit + Fintype.card (Fin (n-2+1)) ≤ n
    simp
    omega
  · change Fintype.card Empty + Fintype.card Empty ≤ n
    simp

theorem degree (F : Type) [Field F] : PolynomiallyBounded (Single.list F family).degree := by
  apply PolynomiallyBounded.id.of_le
  intro n
  rw [Signed.degree,Single.poly]
  apply (total_le _).trans
  unfold family
  split
  · change Fintype.card (Fin (n-2+1)) ≤ n
    simp
    omega
  · change Fintype.card Empty ≤ n
    simp

theorem literal (F : Type) [Field F] [CharZero F] :
    ∃ P : Signed F, P.Total ∧ PolynomiallyBounded P.degree ∧ (∀ n, P.count n = 1) ∧
    P.Easy .circuit ∧ ∀ n ≥ 2, ∃ i, (P.G n i).l + (P.G n i).r = n ∧
      (P.G n i).Width .circuit 1 ∧ ¬(P.G n i).Width .circuit 0 := by
  let P := Single.list F family
  have h : P.Bounded .circuit := ⟨1,fun n _ => small n⟩
  refine ⟨P,fits F,degree F,fun _ => Fintype.card_unit,
    h.upper (fits F).fit (degree F) (Single.count F _),fun n hn => ⟨(),?_,small n,?_⟩⟩
  · change (family n).l + (family n).r = n
    simp [family,hn,l,r,star]
    omega
  · change ¬(family n).Width .circuit 0
    rw [family,ite_eq_left hn]
    exact star_nonzero _

end Outlook
end TensorFrontier.Hom
