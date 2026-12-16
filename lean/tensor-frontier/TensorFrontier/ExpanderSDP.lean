import TensorFrontier.WalkPolynomial

/-!
# The Max-Cut semidefinite optimum and an eigenvalue bound

The supremum ranges over all positive finite coordinate counts,
with one unit vector per vertex. We use the conventional objective
one half of one minus the inner product on each unoriented edge.
-/
noncomputable section
open Finset Real
open scoped Classical BigOperators
namespace TensorFrontier.Expanders

variable {V : Type} [Fintype V] {G : SimpleGraph V}

def unit {n : ℕ} (v : V → Fin n → ℝ) : Prop := ∀ i, ∑ t, v i t * v i t = 1

def objective (G : SimpleGraph V) {n : ℕ} (v : V → Fin n → ℝ) :=
  total G (fun i j => (1 - ∑ t, v i t * v j t) / 2)

def vectorValues (G : SimpleGraph V) : Set ℝ :=
  {x | ∃ n > 0, ∃ v : V → Fin n → ℝ, unit v ∧ x = objective G v}

def sdp (G : SimpleGraph V) := sSup (vectorValues G)

theorem objective_eq (G : SimpleGraph V) {n : ℕ} (v : V → Fin n → ℝ) :
    objective G v = edges G/2 -
      (∑ t, prod (fun i => v i t) (applyA G (fun i => v i t)))/4 := by
  have p (i : V) :
      applyA G (fun j => (1 - ∑ t, v i t * v j t)/2) i =
      (applyA G (fun _ => 1) i -
        ∑ t, v i t * applyA G (fun j => v j t) i) / 2 := by
    simp only [applyA,mul_sum]
    rw [sum_comm (s := univ) (t := univ) (f := fun (t : Fin n) (j : V) =>
      v i t * (if G.Adj i j then v j t else 0)),← sum_sub_distrib,div_eq_mul_inv,sum_mul]
    exact sum_congr rfl fun j _ => by
      by_cases h : G.Adj i j <;> simp [h,div_eq_mul_inv]
  unfold objective edges total
  simp_rw [p]
  rw [show (∑ i, (applyA G (fun _ => 1) i -
        ∑ t, v i t * applyA G (fun j => v j t) i) / 2) =
        ((∑ i, applyA G (fun _ => 1) i) -
        ∑ t, prod (fun i => v i t) (applyA G (fun j => v j t)))/2 by
    simp only [div_eq_mul_inv,← sum_mul,sum_sub_distrib,prod]
    rw [sum_comm (f := fun (i : V) (t : Fin n) => v i t * applyA G (fun j => v j t) i)]]
  ring

theorem unit.trace {n : ℕ} {v : V → Fin n → ℝ} (h : unit v) :
    ∑ t, prod (fun i => v i t) (fun i => v i t) = Fintype.card V := by
  unfold prod
  rw [sum_comm]
  simp [show ∀ i, ∑ t, v i t * v i t = 1 from h]

theorem vector_nonempty (G : SimpleGraph V) : (vectorValues G).Nonempty := by
  let v (_ : V) (_ : Fin 1) : ℝ := 1
  exact ⟨objective G v,1,one_pos,v,fun i => by simp [v],rfl⟩

theorem lowerForm.sdp_bound {s : ℝ} (h : lowerForm G s) :
    sdp G ≤ edges G/2 + s * Fintype.card V / 4 := by
  apply csSup_le (vector_nonempty G)
  rintro _ ⟨n,hn,v,hv,rfl⟩
  have k := sum_le_sum (s := univ) (fun t _ => h (fun i => v i t))
  rw [← mul_sum,hv.trace] at k
  rw [objective_eq]
  linarith only [k]

theorem expansion.sdp_bound [Nonempty V] {s r : ℝ}
    (e : expansion G s) (g : regular G r) (hr : 0 < r) (hs : 0 ≤ s) :
    sdp G ≤ (1/2 + s/(2*r)) * edges G := by
  refine (e.lower g hr.le hs).sdp_bound.trans_eq ?_
  rw [g.edges_eq]
  field_simp
  ring

/-- In particular every real eigenvalue other than the degree has
modulus at most the expansion parameter. -/
theorem expansion.eigen {s r w : ℝ} (e : expansion G s) (g : regular G r)
    (f : V → ℝ) (hn : ∃ i, f i ≠ 0) (h : ∀ i, applyA G f i = w * f i) (hw : w ≠ r) :
    |w| ≤ s := by
  have ht := g.total f
  simp only [h,← mul_sum] at ht
  have hz : ∑ i, f i = 0 := (mul_eq_zero.mp (by rw [sub_mul,ht,sub_self] : (w-r) * ∑ i, f i = 0)).resolve_left (sub_ne_zero.mpr hw)
  have q := e f hz
  rw [funext h,prod_scale,abs_mul,abs_of_nonneg (prod_nn _)] at q
  exact le_of_mul_le_mul_right q (prod_pos hn)

end TensorFrontier.Expanders
