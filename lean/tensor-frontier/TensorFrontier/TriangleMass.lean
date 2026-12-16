import TensorFrontier.GraphContent

/-!
# A lower bound for the relaxation on triangle-free graphs

The quadratic estimate is the triangle-free case of Motzkin–Straus.
We prove it here by squaring weighted neighborhood sums.
-/
noncomputable section
open Finset Real
open scoped Classical BigOperators
namespace TensorFrontier.Expanders

variable {V : Type} [Fintype V] {G : SimpleGraph V}

theorem self_adjoint (G : SimpleGraph V) (p q : V → ℝ) :
    ∑ i, p i * applyA G q i = ∑ i, q i * applyA G p i := by
  simp only [applyA,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    rw [SimpleGraph.adj_comm]
    split <;> ring

theorem disjoint_mass (h : triangleFree G) {p : V → ℝ} (hp : p ∈ simplex V)
    {i j : V} (e : G.Adj i j) : applyA G p i + applyA G p j ≤ 1 := by
  unfold applyA
  rw [← sum_add_distrib,← hp.2]
  refine sum_le_sum fun k _ => ?_
  split_ifs with a b
  · exact (h e b a).elim
  all_goals simp [hp.1 k]

theorem clique_quadratic (h : triangleFree G) {p : V → ℝ} (hp : p ∈ simplex V) :
    ∑ i, p i * applyA G p i ≤ 1/2 := by
  let q := applyA G p
  have row (i : V) : q i * q i + applyA G (fun j => p j * q j) i ≤ q i := by
    change q i * applyA G p i + _ ≤ applyA G p i
    simp only [applyA,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    split
    next e =>
      have a : q i + q j ≤ 1 := disjoint_mass h hp e
      linarith only [mul_le_mul_of_nonneg_left a (hp.1 j)]
    · simp
  have a : (∑ i, p i * (q i * q i)) +
      ∑ i, p i * applyA G (fun j => p j * q j) i ≤ ∑ i, p i * q i := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun i _ => by rw [← mul_add];exact mul_le_mul_of_nonneg_left (row i) (hp.1 i)
  rw [self_adjoint G p] at a
  change (∑ i, p i * (q i * q i)) + (∑ i, p i * q i * q i) ≤ _ at a
  simp only [mul_assoc] at a
  have b : ∑ i, p i * q i ≤ (∑ i, p i * (q i * q i)) + (∑ i, p i) / 4 := by
    rw [div_eq_mul_inv,sum_mul,← sum_add_distrib]
    exact sum_le_sum fun i _ => by
      linarith only [mul_nonneg (hp.1 i) (sq_nonneg (q i-1/2))]
  change ∑ i, p i * q i ≤ _
  linarith only [a,b,hp.2]

theorem energy_table (h : triangleFree G) {p : V → ℝ} (hp : p ∈ simplex V) :
    energy (Angles.table G) p ≤ 2 + √3 := by
  have a : 0 ≤ 2-√3 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have row (i : V) : (∑ j, p j * Angles.table G i j) ≤ √3+(2-√3)*applyA G p i := by
    calc
      _ ≤ ∑ j, (p j * √3 + (2-√3)*(if G.Adj i j then p j else 0)) := by
        refine sum_le_sum fun j _ => ?_
        by_cases e : i = j
        · subst j
          have h₀ : ¬G.Adj i i := fun b => b.ne rfl
          simp only [Angles.table,↓reduceIte,mul_zero,h₀,add_zero]
          exact mul_nonneg (hp.1 i) (sqrt_nonneg _)
        by_cases f : G.Adj i j
        · simp [Angles.table,e,f]
          linarith
        · simp [Angles.table,e,f]
      _ = _ := by rw [sum_add_distrib,← sum_mul,← mul_sum,hp.2,one_mul];rfl
  unfold energy
  calc
    _ ≤ 2 * ∑ i, p i * (√3+(2-√3)*applyA G p i) := by
      gcongr with i
      · exact hp.1 _
      · exact row _
    _ = 2*(√3+(2-√3)*(∑ i, p i * applyA G p i)) := by
      simp_rw [mul_add (p _) (√3),mul_left_comm (p _) (2-√3)]
      rw [sum_add_distrib,← sum_mul,← mul_sum,hp.2,one_mul]
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left (clique_quadratic h hp) a]

theorem table_upper [Nonempty V] (h : triangleFree G) :
    content (Angles.table G) ≤ 2 + √3 := by
  have ne : (simplex V).Nonempty :=
    ⟨fun i => if i = Classical.arbitrary V then 1 else 0,fun i => by dsimp; split <;> norm_num,
      by simp⟩
  exact csSup_le (ne.image _) (by rintro _ ⟨p,hp,rfl⟩;exact energy_table h hp)

theorem edge_total (G : SimpleGraph V) :
    total G (Angles.table G) = 2 * edges G := by
  unfold edges total
  rw [← mul_div_assoc]
  simp only [applyA,mul_sum]
  exact congrArg (fun x : ℝ => x/2) (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    by_cases h : G.Adj i j
    · simp [Angles.table,h,h.ne]
    · simp [h])

theorem cone_lower [Nonempty V] (h : triangleFree G) :
    2 / (2 + √3) * edges G ≤ kappa G := by
  refine le_trans ?_ (realize_lower G)
  rw [edge_total,div_mul_eq_mul_div]
  by_cases e : ∃ i j, G.Adj i j
  · obtain ⟨i,j,e⟩ := e
    have s (u v : V) : Angles.table G u v = Angles.table G v u := by
      simp [Angles.table,eq_comm,SimpleGraph.adj_comm]
    have d := pair_mass s (fun i => by simp [Angles.table]) i j
    have p : 0 < content (Angles.table G) := lt_of_lt_of_le
      (by simp [Angles.table,e,e.ne]) d
    exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (edges_nn _)) p (table_upper h)
  push Not at e
  simp [edges,total,applyA,e]

end TensorFrontier.Expanders
