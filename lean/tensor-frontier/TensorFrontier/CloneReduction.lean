import TensorFrontier.CloneHost
import TensorFrontier.CloneSamples
import TensorFrontier.QuadraticSum
import Mathlib.Algebra.CharZero.Infinite

/-!
# Interpolation on the two sides of a host

With enough spare positions, every selected color matrix can be
obtained by a polynomial number of substitutions in the injection
polynomial. The cost is explicit and independent of the entries.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj

open MvPolynomial
variable {T F σ : Type} [Fintype T] [Field F] {s k n m : ℕ}

abbrev param := ℕ × ℕ

variable (G : Pattern)

def term (Z : Option T → Option T → MvPolynomial σ F)
    (x : G.L → Option T) (y : G.R → Option T) :=
  ∏ e, Z (x (G.left e)) (y (G.right e))

def selected (s k : ℕ) (Z : Option T → Option T → MvPolynomial σ F) :=
  ∑ x : G.L → Option T, ∑ y : G.R → Option T,
    C (factor F k s x * factor F k s y) * term G Z x y

def coarse (p q : param) (Z : Option T → Option T → MvPolynomial σ F) :=
  ∑ x : G.L → Option T, ∑ y : G.R → Option T,
    C ((multiplicity (capacity T p) x : F) * (multiplicity (capacity T q) y : F)) *
      term G Z x y

theorem coarse_eval (p q : param) (Z : Option T → Option T → MvPolynomial σ F) :
    coarse G p q Z = evaluate G (fun a : copies (capacity T p) =>
      fun b : copies (capacity T q) => Z a.1 b.1) := by
  rw [block_sum]
  simp only [coarse,term,map_mul,map_natCast]

theorem available (Z : Option T → Option T → MvPolynomial σ F)
    (hz : ∀ i j, (Z i j).totalDegree ≤ 2)
    (a : G.l + s * Fintype.card T ≤ n) (b : G.r + s * Fintype.card T ≤ m)
    (p q : param) (hp : p ∈ grid G.l s) (hq : q ∈ grid G.r s) :
    Quadratic 1 (poly G F n m) (coarse G p q Z) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (size T _ a p hp)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (size T _ b q hq)
  rw [coarse_eval,← padded G e f,← read_poly]
  exact Quadratic.singleton _ fun i => pad_degree e f _ (fun _ _ => hz _ _) i.1 i.2

omit [Fintype T] in
private theorem distribute {I J : Type} [Fintype J] (S : Finset I) (c : I → F)
    (z : I → J → F) (f : J → MvPolynomial σ F) :
    (∑ i ∈ S, C (c i) * ∑ j, C (z i j) * f j) =
      ∑ j, C (∑ i ∈ S, c i * z i j) * f j := by
  simp only [mul_sum,← mul_assoc,← map_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => by rw [map_sum,sum_mul]

theorem collapse (Z : Option T → Option T → MvPolynomial σ F)
    (u v : param → F)
    (hu : ∀ x : G.L → Option T, ∑ p ∈ grid G.l s, u p *
      (multiplicity (capacity T p) x : F) = factor F k s x)
    (hv : ∀ y : G.R → Option T, ∑ q ∈ grid G.r s, v q *
      (multiplicity (capacity T q) y : F) = factor F k s y) :
    selected G s k Z =
      ∑ w ∈ grid G.l s ×ˢ grid G.r s, C (u w.1 * v w.2) * coarse G w.1 w.2 Z := by
  let r (w : param × param) (z : (G.L → Option T) × (G.R → Option T)) :=
    (multiplicity (capacity T w.1) z.1 : F) * (multiplicity (capacity T w.2) z.2 : F)
  have e := distribute (grid G.l s ×ˢ grid G.r s) (fun w => u w.1 * v w.2)
    r (fun z => term G Z z.1 z.2)
  simp only [Fintype.sum_prod_type,r] at e
  refine Eq.trans ?_ e.symm
  unfold selected
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [← hu,← hv,sum_product,sum_mul_sum]
  congr 2
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def cloneCost (s : ℕ) := (G.l+1)*(s+1)*((G.r+1)*(s+1))

theorem clone_transfer [CharZero F] (Z : Option T → Option T → MvPolynomial σ F)
    (hz : ∀ i j, (Z i j).totalDegree ≤ 2)
    (hs : s ≤ G.l) (ht : s ≤ G.r)
    (a : G.l + s * Fintype.card T ≤ n) (b : G.r + s * Fintype.card T ≤ m) :
    Quadratic (cloneCost G s) (poly G F n m) (selected G s k Z) := by
  obtain ⟨u,hu⟩ := selectors F G.L T k s hs
  obtain ⟨v,hv⟩ := selectors F G.R T k s ht
  refine Quadratic.combine (N := 1) (grid G.l s ×ˢ grid G.r s) (fun w => u w.1 * v w.2)
    (fun w => coarse G w.1 w.2 Z) (fun w h => ?_) (collapse G Z u v hu hv) ?_
  · obtain ⟨hp,hq⟩ := mem_product.mp h
    exact available G Z hz a b _ _ hp hq
  · simp [cloneCost,card_product,grid_size]

end TensorFrontier.Hom.Inj
