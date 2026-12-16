import TensorFrontier.OccurrenceGap

/-!
# The twelve-checker construction and its two numerical thresholds

The larger wheel gives 144 vertices per repeated equation and a
maximum cut of 210 per equation plus two per true equation. The
vertex count matters when we add the geometric offset. Both
thresholds in this file compare the residual to 211.5 per equation.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity

open Hardness

def SmallGap (m t : ℝ) (b : Bool) :=
  if b then (211998/1000)*t ≤ m else m ≤ (211002/1000)*t

def Sized (c : ℚ) : Problem (Symbol (Fin 3)) := fun w b =>
  ∃ (n : ℕ) (p : Parameter) (G : Network (Fin n)) (t : ℝ),
    0 < n ∧ 0 < t ∧ (n:ℝ) = 144*t ∧ w = encode p (matrix G) ∧
    low p = (c:ℝ)*t ∧ SmallGap G.maxCut t b

theorem sized {r : ℕ} {c : ℚ} (pos : 0 < r) (W : Wheel r 12)
    (w : List (Letter r 12)) (b : Bool) (hw : Regular r 12 c w b) :
    Sized c (w.map (translate W)) b := by
  obtain ⟨n,p,P,hn,rfl,hp,hgap⟩ := hw
  refine ⟨_,p,P.numbered W,Form.count (Fin n) r,?_,?_,?_,P.translated W p,hp,?_⟩
  · rw [vertices]; unfold order; positivity
  · rw [Form.count,Fintype.card_fin]; positivity
  · rw [vertices,Form.count,Fintype.card_fin]
    norm_num [order]; ring
  obtain ⟨a,best,max⟩ := P.maximum W
  rw [Form.numbered_price,max]
  have eq : baseScore 12 = 210 := by norm_num [baseScore]
  rw [eq]
  cases b
  · change _ ≤ _
    have h : P.satisfied a ≤ _ := hgap a
    linarith only [h]
  · change _ ≤ _
    obtain ⟨z,hz⟩ := hgap
    linarith only [best z,hz]

theorem sized_hard (pcp : Bounded.HastadInput) (c : ℚ) (hc : 0 < c) :
    NPHard (Sized c) := by
  obtain ⟨R,avail⟩ := twelve
  obtain ⟨r,big,pos,hard⟩ := Bounded.regularize pcp 12 c hc R
  obtain ⟨W⟩ := avail r big
  have : Finite (Letter r 12) := Fintype.finite inferInstance
  exact hard.map (translate W) (sized pos W)

def shortCut : ℚ := 2115000/10031
def longCut : ℚ := 211500/1001

theorem short_compare {n : ℕ} {m a t : ℝ} (b : Bool)
    (ht : 0 < t) (hn : (n : ℝ) = 144*t) (bounds : SmallGap m t b)
    (ha : |a - (30*n+m)| ≤ 1/10000 * (30*n+m)) :
    Network.decideHigh n a (shortCut*t) ↔ b = true := by
  rw [Network.decideHigh,Network.subtract,shortCut]
  push_cast
  obtain ⟨l,r⟩ := abs_le.mp ha
  cases b
  · simp only [SmallGap,Bool.false_eq_true,↓reduceIte] at bounds ⊢
    exact iff_of_false (by linarith only [r,hn,bounds,ht]) id
  · exact iff_of_true (by
      change _ ≤ _ at bounds
      linarith only [l,hn,bounds,ht]) rfl

theorem long_compare {a m t : ℝ} (b : Bool) (ht : 0 < t)
    (bounds : SmallGap m t b) (ha : |a-m| ≤ (1/1000)*m) :
    1001*(longCut*t) < 1000*a ↔ b = true := by
  rw [longCut]
  push_cast
  obtain ⟨l,r⟩ := abs_le.mp ha
  cases b
  · change _ ≤ _ at bounds
    exact iff_of_false (by linarith only [r,bounds,ht]) Bool.false_ne_true
  · change _ ≤ _ at bounds
    exact iff_of_true (by linarith only [l,bounds,ht]) rfl

end TensorFrontier.Cubic.Parity
