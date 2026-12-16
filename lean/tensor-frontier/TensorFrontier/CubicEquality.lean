import TensorFrontier.InflatedScore

/-!
# The exact geometric reduction

One Boolean cut in the original graph pays for all the joining
edges after charging the internal deficits. Every cut extends in
the other direction with all 30 internal edges per copy crossing.
-/
noncomputable section
open Finset
open scoped BigOperators Classical
namespace TensorFrontier.Cubic

variable {V W : Type} {d : V → V → ℝ} {u v x y z P Q : V}
open Node
namespace Network
variable (G : Network V)

variable {a b c : V × Node}
open Valid
variable [Fintype V] {D : V × Node → V × Node → ℝ} {A B : V × Node}


def rounded (D : V × Node → V × Node → ℝ) (A B : V × Node) (v : V) :=
  Cubic.choose D A B (tips v)

theorem joins (h : Valid D) (A B : V × Node) :
    (∑ v, G.externalSum D v)/2 ≤ (∑ v, error D A B (tips v)) + G.value (rounded D A B) := by
  let f := rounded D A B
  let g (z : Port V) := D (tips z.1 z.2) (target A B (f z.1))
  have at_port (v : V) (i : Fin 3) :
      D (tips v i) (tips (G.mate (v,i)).1 (G.mate (v,i)).2) ≤
        g (v,i) + cut f v (G.dst v i) + g (G.mate (v,i)) :=
    bridge h A B _ _ _ _
  have bound := sum_le_sum (s := univ) (fun v _ =>
    sum_le_sum (s := univ) (fun i _ => at_port v i))
  simp only [sum_add_distrib] at bound
  rw [G.reverse g] at bound
  change (∑ v, ∑ i, D (tips v i) (tips (G.mate (v,i)).1 (G.mate (v,i)).2))/2 ≤
    (∑ v, ∑ i, g (v,i)) + (∑ v, ∑ i, cut f v (G.dst v i))/2
  linarith only [bound]

abbrev result := 30 * (Fintype.card V:ℝ) + G.maxCut

theorem upper [Nonempty V] (D : V × Node → V × Node → ℝ) (h : Valid D) :
    G.inflate.score D ≤ G.result := by
  have : Nonempty Node := ⟨terminal 0⟩
  obtain ⟨A,B,diam⟩ := has_diameter D
  rw [G.split_score h]
  have local_sum := sum_le_sum (s := univ) (fun v _ => inside h diam v)
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at local_sum
  unfold result
  linarith only [local_sum,G.joins h A B,G.cut_le (rounded D A B)]

def lift (c : V → Bool) (x : V × Node) := if x.2.shore then c x.1 else !c x.1

omit [Fintype V] in
theorem lifted (f : V → Bool) (v : V) :
    internalSum (cut (lift f)) v = 30 := by
  simp only [internalSum,branchSum,Valid.length,cut,lift,shore]
  cases f v <;> norm_num [bit]

theorem lift_score (f : V → Bool) :
    G.inflate.value (lift f) = 30 * Fintype.card V + G.value f := by
  rw [value,G.split_score (cut_cat _).valid]
  simp_rw [lifted]
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]
  rfl

theorem lower : G.result ≤ G.inflate.maxCut := by
  rw [result,maxCut,← G.lift_score]
  exact cut_le ..

variable [Nonempty V]

theorem cut_eq : G.inflate.maxCut = 30 * Fintype.card V + G.maxCut :=
  le_antisymm (G.upper _ (cut_cat G.inflate.best).valid) G.lower

theorem cat_eq : G.inflate.kappa = 30 * Fintype.card V + G.maxCut :=
  G.inflate.sandwiched CAT cut_cat (fun _ => CAT.valid) G.lower G.upper

theorem ptolemy_eq : G.inflate.kappaP = 30 * Fintype.card V + G.maxCut :=
  G.inflate.sandwiched Valid (fun c => (cut_cat c).valid) (fun _ => id) G.lower G.upper

end Network

end TensorFrontier.Cubic
