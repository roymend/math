import TensorFrontier.MatrixDeletion
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Gaps between multiplicities

With at most D types there is a threshold at most D times the
required margin which no multiplicity approaches from above.
Deleting all types below the threshold costs at most D² margins.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj.Saturated

variable {X Y : Type} [Fintype X] (M : X → Y → Bool)

def types : Finset (Y → Bool) := univ.image M
def howMany (z : Y → Bool) := (univ.filter fun x => M x = z).card
def mass (x : X) := howMany M (M x)
def rare (h : ℕ) := univ.filter fun x => mass M x < h

@[simp] theorem not_rare {h : ℕ} {x : X} : x ∉ rare M h ↔ h ≤ mass M x := by
  simp [rare]

theorem mass_eq {x y : X} (e : M x = M y) : mass M x = mass M y :=
  congrArg (howMany M) e

theorem rare_size (h : ℕ) : (rare M h).card ≤ (types M).card * h := by
  let f (z : Y → Bool) := (rare M h).filter fun x => M x = z
  have b (z : Y → Bool) : (f z).card ≤ h := by
    rcases (f z).eq_empty_or_nonempty with e|⟨x,hx⟩
    · simp [e]
    obtain ⟨i,j⟩ := mem_filter.mp hx
    have t := (mem_filter.mp i).2
    rw [mass,j] at t
    exact (card_le_card (show f z ⊆ _ from
      filter_subset_filter _ (subset_univ (rare M h)))).trans t.le
  have sub : rare M h ⊆ (types M).biUnion f := fun x hx =>
    mem_biUnion.mpr ⟨M x,mem_image_of_mem M (mem_univ x),mem_filter.mpr ⟨hx,rfl⟩⟩
  calc
    _ ≤ ∑ z ∈ types M, (f z).card := (card_le_card sub).trans card_biUnion_le
    _ ≤ ∑ _ ∈ types M, h := sum_le_sum fun z _ => b z
    _ = _ := by simp

def Margin (h L : ℕ) := ∀ x, h ≤ mass M x → h+L ≤ mass M x

theorem gap {D L : ℕ} (b : (types M).card ≤ D) (p : 0 < L) :
    ∃ h ≤ D*L, Margin M h L ∧ (rare M h).card ≤ D*(D*L) := by
  let used := (types M).image fun z => howMany M z / L
  have c : used.card < (range (D+1)).card := by
    rw [card_range]
    exact Nat.lt_succ_of_le (card_image_le.trans b)
  obtain ⟨i,a,t⟩ := exists_mem_notMem_of_card_lt_card c
  have le := Nat.mul_le_mul_right L (Nat.le_of_lt_succ (mem_range.mp a))
  refine ⟨i*L,le,?_,(rare_size M _).trans (Nat.mul_le_mul b le)⟩
  intro x hx
  have ge := (Nat.le_div_iff_mul_le p).mpr hx
  have ne : mass M x / L ≠ i :=
    fun e => t (mem_image.mpr ⟨_,mem_image_of_mem M (mem_univ x),e⟩)
  have hi : i+1 ≤ mass M x / L := by omega
  simpa [Nat.succ_mul] using (Nat.le_div_iff_mul_le p).mp hi

end TensorFrontier.Hom.Inj.Saturated
