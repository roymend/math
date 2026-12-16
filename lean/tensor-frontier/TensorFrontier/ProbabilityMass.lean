import TensorFrontier.Planar

/-!
# Identifying the content with the probability maximum

The polygon proof uses homogeneous weights on a periodic sequence.
Here we recover the literal maximum over probability vectors indexed
by vertices and verify its attainment, including coincident vertices.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.OddGraph
open Polygon
variable {m : ℕ} {X : Type*} [MetricSpace X] (x : Vertex m → X)

def probability (m : ℕ) : Set (Vertex m → ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

theorem probability_compact (m : ℕ) : IsCompact (probability m) := by
  have h : IsClosed (probability m) := by
    change IsClosed (Set.Ici (0 : Vertex m → ℝ) ∩ {p | ∑ i, p i = 1})
    exact isClosed_Ici.inter (isClosed_eq (by fun_prop) continuous_const)
  apply (isCompact_Icc (a := (0 : Vertex m → ℝ)) (b := 1)).of_isClosed_subset h
  rintro p ⟨hp,hs⟩
  refine ⟨hp,fun i => ?_⟩
  exact (single_le_sum (f := p) (fun i _ => hp i) (mem_univ i)).trans_eq hs

def joint (p : Vertex m → ℝ) : ℝ :=
  2 * ∑ i, p i * ∑ j, p j * dist (x i) (x j)

def normalized (m : ℕ) (w : ℕ → ℝ) (i : Vertex m) :=
  w i / mass w (2*m+1)

theorem normalized_mem (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) (hp : 0 < mass w (2*m+1)) :
    normalized m w ∈ probability m := by
  refine ⟨fun i => div_nonneg (hw i) hp.le,?_⟩
  simp only [normalized,← Finset.sum_div,Fin.sum_univ_eq_sum_range]
  exact div_self hp.ne'

theorem normalized_value (w : ℕ → ℝ) :
    joint x (normalized m w) =
      2 * quad (sequence x) (2*m+1) w / (mass w (2*m+1))^2 := by
  unfold joint normalized quad
  simp only [← Fin.sum_univ_eq_sum_range,at_fin]
  simp_rw [div_mul_eq_mul_div,← Finset.sum_div,mul_div_assoc',← Finset.sum_div]
  ring

theorem value_of_simplex (p : Vertex m → ℝ) (hp : p ∈ probability m) :
    joint x p ∈ values (sequence x) (2*m+1) := by
  let w := sequence p
  have hs : mass w (2*m+1) = 1 := by
    simp only [w,mass,← Fin.sum_univ_eq_sum_range,at_fin]
    exact hp.2
  refine ⟨w,fun i => hp.1 _,by rw [hs];norm_num,?_⟩
  have h : normalized m w = p := by
    funext i
    rw [normalized,hs,div_one]
    exact at_fin p i
  rw [← normalized_value,h]

theorem values_eq :
    values (sequence x) (2*m+1) = joint x '' probability m := by
  ext z
  constructor
  · rintro ⟨w,hw,hp,rfl⟩
    exact ⟨_,normalized_mem w hw hp,normalized_value x w⟩
  · rintro ⟨p,hp,rfl⟩
    exact value_of_simplex x p hp

theorem maximum :
    ∃ p ∈ probability m,
      (∀ q ∈ probability m, joint x q ≤ joint x p) ∧
        content (sequence x) (2*m+1) = joint x p := by
  have ne : (probability m).Nonempty := by
    refine ⟨fun i => if i = 0 then 1 else 0,fun i => ?_,by simp⟩
    by_cases hi : i = 0 <;> simp [hi]
  have co : Continuous (joint x) := by unfold joint; fun_prop
  obtain ⟨p,hp,hi⟩ := (probability_compact m).exists_isMaxOn ne co.continuousOn
  refine ⟨p,hp,fun q hq => hi hq,?_⟩
  rw [content,values_eq]
  exact (show IsGreatest (joint x '' probability m) (joint x p) from
    ⟨⟨p,hp,rfl⟩,by rintro _ ⟨q,hq,rfl⟩;exact hi hq⟩).csSup_eq

end TensorFrontier.OddGraph
