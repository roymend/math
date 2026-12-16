import TensorFrontier.Variance
import TensorFrontier.Median

/-!
# From finite price tests to a median problem

`Tests` collects three consequences of normalization proved in
`ActualTests`. Only lower bounds for the costs of stars are needed.
-/
noncomputable section
open Real Finset Set
namespace TensorFrontier.Wire

/-- Tomar 2.2 and 5.4 motivate this side test in angle coordinates.
The proof in `FootTest` uses the infinitesimal separation of the
rescaled segments. No tangent-cone angle theorem is assumed. -/
def SideTest (a b R p : ℝ) : Prop :=
  ∃ c J : ℝ, -1 ≤ c ∧ c ≤ 0 ∧ a^2 + R^2 - 2*a*R*c ≤ p^2 ∧ J ≤ 1 ∧
    (a+b+√(a^2+R^2-2*a*R*c)+√(b^2+R^2+2*b*R*c))/2 ≤ J

theorem SideTest.ray {a b R p : ℝ} (h : SideTest a b R p) (hR : 0 < R) :
    Nonempty (Ray a b R p) := by
  obtain ⟨c,J,hc,hc',hp,hJ,hside⟩ := h
  refine ⟨⟨-R*c, by nlinarith, by nlinarith, by linarith, ?_⟩⟩
  rw [show a^2+R^2+2*a*(-R*c) = a^2+R^2-2*a*R*c by ring,
    show b^2+R^2-2*b*(-R*c) = b^2+R^2+2*b*R*c by ring]
  linarith

variable {n : ℕ} {X : Type*} [MetricSpace X]

/-- Local spectral tests. The distances are measured in units of the
normalized shared bit. -/
structure Tests (p : Fin n → X) : Prop where
  uniform : 2*(∑ j, ∑ i, dist (p i) (p j)) ≤ (n:ℝ)^2
  triple : ∀ i j k, Mass (dist (p i) (p j)) (dist (p k) (p i)) (dist (p k) (p j))
  sides : ∀ (i j k : Fin n) (g : Arc (p i) (p j)) (s : ℝ),
    0 < s → s < dist (p i) (p j) → 0 < dist (p k) (g.pt s) →
    (∀ t ∈ Icc 0 (dist (p i) (p j)), dist (p k) (g.pt s) ≤ dist (p k) (g.pt t)) →
    SideTest s (dist (p i) (p j)-s) (dist (p k) (g.pt s)) (dist (p k) (p i)) ∧
    SideTest (dist (p i) (p j)-s) s (dist (p k) (g.pt s)) (dist (p k) (p j))

/-- A lower bound on the distance sum from any star center. -/
def Star (p : Fin n → X) (H : ℝ) : Prop := ∀ y, H ≤ ∑ i, dist (p i) y

variable {p : Fin n → X} {H : ℝ}

theorem Tests.diameter (h : Tests p) (hn : 0 < n) :
    ∃ i j, dist (p i) (p j) ≤ 1 ∧ ∀ k l, dist (p k) (p l) ≤ dist (p i) (p j) := by
  let z : Fin n := ⟨0,hn⟩
  obtain ⟨⟨i,j⟩,_,hb⟩ := exists_max_image univ (fun ij : Fin n × Fin n =>
    dist (p ij.1) (p ij.2)) ⟨(z,z),mem_univ _⟩
  exact ⟨i,j,(h.triple i j i).unit,fun k l => hb (k,l) (mem_univ _)⟩

theorem Tests.initial_bound (h : Tests p) (hX : CAT0 X) (hn : 0 < n)
    (hH : 0 ≤ H) (price : Star p H) {D : ℝ} (hD : 0 ≤ D)
    (hd : ∀ i j, dist (p i) (p j) ≤ D) : 4*H^2 ≤ D*(n:ℝ)^2 := by
  have h0 := Variance.cost_sq p hX hn hH price
  have h1 : Variance.pairs p ≤ D*(∑ j, ∑ i, dist (p i) (p j)) := by
    unfold Variance.pairs Variance.F
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [mul_sum]
    exact sum_le_sum fun i _ => by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hd i j) dist_nonneg
  linarith only [h0,h1,mul_le_mul_of_nonneg_left h.uniform hD]

/-- Supply every site with its projection onto one common arc. -/
theorem Tests.project (h : Tests p) {i j : Fin n} (g : Arc (p i) (p j))
    (hD : 0 < dist (p i) (p j))
    (hd : ∀ k l, dist (p k) (p l) ≤ dist (p i) (p j)) :
    ∃ x : Fin n → Site (dist (p i) (p j)), ∀ k t, (x k).r t = dist (p k) (g.pt t) := by
  have each (k : Fin n) : ∃ a : Site (dist (p i) (p j)),
      ∀ t, a.r t = dist (p k) (g.pt t) := by
    obtain ⟨s,hs,hm⟩ := g.exists_foot (p k)
    refine ⟨{ s := s, r := fun t => dist (p k) (g.pt t), left := hs.1, right := hs.2
              nonneg := fun _ _ _ => dist_nonneg
              diamL := by rw [g.start]; exact hd k i
              diamR := by rw [g.finish]; exact hd k j
              projL := ?_, projR := ?_, triangle := ?_, cn := ?_, mass := ?_, rays := ?_ },
              fun _ => rfl⟩
    · simpa only [sub_zero] using g.pythagoras (p k) hs hm Arc.zero_mem
    · linarith only [g.pythagoras (p k) hs hm Arc.end_mem]
    · intro t t0 t1
      have htri := dist_triangle (p k) (g.pt s) (g.pt t)
      rwa [g.iso s hs t ⟨t0,t1⟩, abs_sub_comm] at htri
    · intro t t0 t1
      rw [g.start, g.finish]
      exact g.unit_compare (p k) hD ⟨t0,t1⟩
    · rw [g.start, g.finish]
      exact h.triple i j k
    · intro h0 h1 h2
      have e := h.sides i j k g s h0 h1 h2 hm
      rw [g.start,g.finish]
      exact ⟨e.1.ray h2,e.2.ray h2⟩
  exact Classical.axiomOfChoice each

end TensorFrontier.Wire
