import PrimeBounds.Target
import PrimeBounds.Division
/-!
# Presenting one cut at three local centers and moving its ends
-/
noncomputable section
open OAI.MatrixMultiplication OAI.LinearAlgebra.SpectralBooks
open OAI.HyperbolicObstruction
open scoped Classical BigOperators Topology RealInnerProductSpace
namespace PrimeBounds
open SiteTensor
namespace Path
open Circuit.Solve
variable {k q : ℕ}
variable {K X Y : Type} [Field K] [MetricSpace X] [MetricSpace Y]
variable {P : SpectralPlacementPrices K X} {Q : SpectralPlacementPrices K Y}
variable {L J H : Type} {d : ℕ} [Fintype J] [Fintype L] [Fintype H]

variable (P : SpectralPlacementPrices K X)

theorem transfer (p r : Leg J → X) (f : Row J L → K) :
    quoteAt P p f ≤ quoteAt P r f + (∑ i, dist (p i) (r i)) * fee L := by
  have h := P.transport (⟨fun _ => L,inferInstance,f⟩ : Raw (Leg J) K) p r
  rw [Real.dist_eq] at h
  rw [Finset.sum_mul]
  exact sub_le_iff_le_add'.mp (le_trans (le_abs_self _) h)

variable [Nonempty X] [Nonempty H]

theorem send {s t u : Finset (Leg J)} (x y z : X) (r : Leg J → X)
    (hs : ∀ i ∈ s, r i = x) (ht : ∀ i ∈ t, r i = y) (hu : ∀ i ∈ u, r i = z)
    {U V W : H → Row J L → K} (h : ∀ l, Uses s (U l) ∧ Uses t (V l) ∧ Uses u (W l)) :
    quoteAt P r (∑ l, W l * U l * V l) ≤ P.diagonal {x,y,z} * fee H := by
  let w : View X H := fun a l l' =>
    (x = a → l = l') ∧ (y = a → l = l') ∧ (z = a → l = l')
  have ha : Factors (here r) w (fun a l => U l a) := by
    apply site x
    intro a b i j hab hij
    rw [hij.1 rfl]
    exact (h j).1 a b (fun l hl => hab l (hs l hl))
  have hb : Factors (here r) w (fun a l => V l a) := by
    apply site y
    intro a b i j hab hij
    rw [hij.2.1 rfl]
    exact (h j).2.1 a b (fun l hl => hab l (ht l hl))
  have hc : Factors (here r) w (fun a l => W l a) := by
    apply site z
    intro a b i j hab hij
    rw [hij.2.2 rfl]
    exact (h j).2.2 a b (fun l hl => hab l (hu l hl))
  apply (quote_table P r _).bound (tripleCost P x y z H) ((hc.mul ha).mul hb)
  intro a
  simp only [Finset.sum_apply,Pi.mul_apply,one_mul]

def assignment (s t : Finset (End k)) (x y z : X) (i : End k) :=
  if i ∈ s then x else if i ∈ t then y else z

variable {s t u : Finset (End k)}

omit [Nonempty X] [MetricSpace X] in
theorem Divides.assigned (h : Divides s t u) (x y z : X) :
    (∀ i ∈ s, assignment s t x y z i = x) ∧ (∀ i ∈ t, assignment s t x y z i = y) ∧
    (∀ i ∈ u, assignment s t x y z i = z) := by
  refine ⟨fun i hi => ite_eq_left hi,?_,?_⟩
  · intro i hi
    simp [assignment,hi,Finset.disjoint_right.mp h.1 hi]
  · intro i hi
    rw [h.2,Finset.mem_compl,Finset.mem_union,not_or] at hi
    simp [assignment,hi]

omit [Nonempty X] in
theorem Divides.mileage (h : Divides s t u) (a : Layout k q X) (x y z : X) :
    (∑ i, dist (a.site i) (assignment s t x y z i)) =
      2 * width k - (a.saving s x + a.saving t y + a.saving u z) := by
  obtain ⟨hs,ht,hu⟩ := h.assigned x y z
  let f (i) := 1 - dist (a.site i) (assignment s t x y z i)
  have sum : ∑ i, f i = a.saving s x + a.saving t y + a.saving u z := by
    rw [← Finset.sum_add_sum_compl (s ∪ t),Finset.sum_union h.1,← h.2]
    unfold Layout.saving
    congr 1
    · congr 1
      · exact Finset.sum_congr rfl fun i hi => by simp [f,hs i hi]
      · exact Finset.sum_congr rfl fun i hi => by simp [f,ht i hi]
    · exact Finset.sum_congr rfl fun i hi => by simp [f,hu i hi]
  rw [← sum]
  simp only [f,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,ends]
  ring

end Path
end PrimeBounds
