import TensorFrontier.EquilateralLink
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The CAT(0) relaxation on a general finite graph

Edges are counted once in the objective. The quadratic average uses
ordered pairs and includes the factor two. Only nonconstant distance
tables enter the supremum, as in the definition of κ.
-/
noncomputable section
open Finset Real
open scoped Classical BigOperators
namespace TensorFrontier.Expanders

variable {V : Type} [Fintype V] {G : SimpleGraph V}

def applyA (G : SimpleGraph V) (f : V → ℝ) (x : V) :=
  ∑ y, if G.Adj x y then f y else 0

def total (G : SimpleGraph V) (d : V → V → ℝ) :=
  (∑ x, applyA G (d x) x)/2

def edges (G : SimpleGraph V) := total G (fun _ _ => 1)

def regular (G : SimpleGraph V) (r : ℝ) := ∀ x, applyA G (fun _ => 1) x = r

def triangleFree (G : SimpleGraph V) : Prop :=
  ∀ ⦃x y z⦄, G.Adj x y → G.Adj y z → ¬G.Adj x z

theorem regular.edges_eq {r : ℝ} (h : regular G r) :
    edges G = Fintype.card V * r / 2 := by
  simp [edges,total,show ∀ x, applyA G (fun _ => 1) x = r from h]

theorem edges_nn (G : SimpleGraph V) : 0 ≤ edges G := by
  unfold edges total applyA
  exact div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num)
    (by norm_num)

def simplex (V : Type) [Fintype V] := {p : V → ℝ | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

def energy (d : V → V → ℝ) (p : V → ℝ) := 2 * ∑ i, p i * ∑ j, p j * d i j

def content (d : V → V → ℝ) := sSup (energy d '' simplex V)

theorem simplex_compact (V : Type) [Fintype V] : IsCompact (simplex V) := by
  have h : IsClosed (simplex V) := by
    change IsClosed (Set.Ici (0 : V → ℝ) ∩ {p | ∑ i, p i = 1})
    exact isClosed_Ici.inter (isClosed_eq (by fun_prop) continuous_const)
  apply (isCompact_Icc (a := (0 : V → ℝ)) (b := 1)).of_isClosed_subset h
  rintro p ⟨hp,hs⟩
  exact ⟨hp,fun i => (single_le_sum (f := p) (fun i _ => hp i) (mem_univ i)).trans_eq hs⟩

theorem content_upper {p : V → ℝ} (d : V → V → ℝ) (hp : p ∈ simplex V) :
    energy d p ≤ content d := by
  have k : Continuous (energy d) := by unfold energy; fun_prop
  exact le_csSup ((simplex_compact V).image k).bddAbove ⟨p,hp,rfl⟩

theorem pair_mass {d : V → V → ℝ} (hs : ∀ i j, d i j = d j i)
    (hz : ∀ i, d i i = 0) (i j : V) : d i j ≤ content d := by
  let p (k : V) : ℝ := (if k = i then 1/2 else 0) + (if k = j then 1/2 else 0)
  have hp : p ∈ simplex V := by
    constructor
    · intro k
      unfold p
      split_ifs <;> norm_num
    · simp [p,sum_add_distrib]
      norm_num
  refine le_trans (le_of_eq ?_) (content_upper d hp)
  simp only [energy,p,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq',
    mem_univ,↓reduceIte,hz,hs j i]
  ring

def scores (G : SimpleGraph V) : Set ℝ :=
  {w | ∃ (X : Type) (_ : MetricSpace X), CAT0 X ∧ ∃ x : V → X,
     (∃ i j, dist (x i) (x j) ≠ 0) ∧
     w = total G (fun i j => dist (x i) (x j))/content (fun i j => dist (x i) (x j))}

def kappa (G : SimpleGraph V) := sSup (scores G)

theorem scores_bdd (G : SimpleGraph V) : BddAbove (scores G) := by
  refine ⟨edges G,?_⟩
  rintro w ⟨X,m,h,x,_,rfl⟩
  let d (i j : V) := dist (x i) (x j)
  have up (i j : V) : d i j ≤ content d :=
    pair_mass (d := d) (fun _ _ => dist_comm _ _) (fun _ => dist_self _) i j
  change total G d/content d ≤ _
  rcases lt_trichotomy (content d) 0 with hn|hn|hn
  · have empty : IsEmpty V := ⟨fun i => (not_le.mpr hn)
      ((show 0 ≤ d i i from dist_nonneg).trans (up i i))⟩
    simp [total,edges]
  · rw [hn,div_zero]
    exact edges_nn _
  rw [div_le_iff₀ hn,edges,total,total,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  simp only [applyA,sum_mul]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  split
  · simpa only [one_mul] using up i j
  · simp

theorem realize_lower (G : SimpleGraph V) [Nonempty V] :
    total G (Angles.table G) / content (Angles.table G) ≤ kappa G := by
  obtain ⟨X,m,h,x,e⟩ := Angles.realize G
  by_cases p : ∃ i j : V, i ≠ j
  · obtain ⟨i,j,p⟩ := p
    apply le_csSup (scores_bdd G)
    refine ⟨X,m,h,x,⟨i,j,?_⟩,by simp_rw [e]⟩
    rw [e]
    simp only [Angles.table,p,↓reduceIte]
    split <;> positivity
  push Not at p
  have emp : scores G = ∅ := Set.eq_empty_iff_forall_notMem.mpr (by
    rintro _ ⟨_,_,_,f,⟨i,j,k⟩,_⟩
    exact k (by rw [p i j,dist_self]))
  have z (i j : V) : Angles.table G i j = 0 := by simp [Angles.table,p i j]
  simp [total,applyA,z,kappa,emp,Real.sSup_empty]

end TensorFrontier.Expanders
