import TensorFrontier.ColorFeed
import OAI.LinearAlgebra.MatrixExponent.Rectangle.Model

/-!
# Restricting a graph tensor power to rectangular multiplication

The conclusion is the exact finite rank predicate in OpenAI's library.
No grouping or monotonicity theorem is taken as a hypothesis.
-/
noncomputable section
open scoped Classical
open OAI.LinearAlgebra.MatrixExponent
namespace TensorFrontier.OddGraph
open Color

variable {V : Type} [Fintype V] {E : V → V → Prop} {g : V → Color}
    {F : Type*} [Field F] {d s i j k r m : ℕ}

theorem Codes.restrict (L : Codes E g d s i j k) (sy : ∀ u v, E u v → E v u)
    (hr : ((graphTensor F E sy d).power s).RankLE r) : Rectangle.RankLE F i j k r := by
  obtain ⟨a,ha⟩ := hr
  let X (t : Fin r) (x : Fin i × Fin k) (u : V) :=
    if g u = A then a t u (L.xword x u) else 1
  let Y (t : Fin r) (y : Fin k × Fin j) (u : V) :=
    if g u = C then a t u (L.yword y u) else 1
  let Z (t : Fin r) (z : Fin i × Fin j) (u : V) :=
    if g u = B then a t u (L.zword z u) else 1
  refine ⟨fun t x => ∏ u, X t x u,fun t y => ∏ u, Y t y u,fun t z => ∏ u, Z t z u,?_⟩
  intro x y z
  refine Eq.trans ?_ (L.entry F sy x y z)
  rw [ha]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun u _ => ?_
  cases h : g u <;> simp [X,Y,Z,feed,h]

theorem rectangle (hm : 2 ≤ m) (hd : 2 ≤ d)
    (hr : ((tensor F m d).power s).RankLE r) :
    let N := d^(s*(m-1))
    Rectangle.RankLE F (N^(m+1)) N N r := by
  obtain ⟨ha,hb,hc⟩ := counts hm
  have hd' : 0 < d := by omega
  let L : Codes (@Adj m) color d s (d^(s*(m^2-1))) (d^(s*(m-1))) (d^(s*(m-1))) :=
    ⟨⟨0,hd'⟩,makeCode _ _ _ _ hd' s ha,makeCode _ _ _ _ hd' s hc,makeCode _ _ _ _ hd' s hb⟩
  have e : (m-1)*(m+1) = m^2-1 := by
    obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [hl,Nat.succ_sub_one]
    have : l * (l.succ+1)+1 = l.succ^2 := by simp only [Nat.succ_eq_add_one]; ring
    omega
  dsimp only
  rw [← pow_mul,mul_assoc,e]
  exact L.restrict sym hr

end TensorFrontier.OddGraph
