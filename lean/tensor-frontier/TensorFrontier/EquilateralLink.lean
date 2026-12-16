import TensorFrontier.AngularJoint
import TensorFrontier.ComparisonCone
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# A CAT(0) realization for a graph with two distances

Join the nonedges by angular intervals of length 2π/3. At unit radius
the nonedges have length √3 and the edges length 2. This concerns the
CAT(0) optimization, with no assertion of spectral realization.
-/
noncomputable section
open Set Real
open scoped Classical
namespace TensorFrontier.Angles

universe uD
variable {V : Type uD} {G : SimpleGraph V} {x y z : Direction G}
  {u v i j : V} {s t r : ℝ}

variable [Finite V]

private theorem across (a : Hit x u s) (b : Hit y v t) (h : G.Adj u v)
    (e : δ x y = s+len+t) (hp : s+len+t < π) :
    Span facing x y (s+len+t) := by
  have ns := a.range.1
  have nt := b.range.1
  have p : δ x (node G v) = s+len := by
    have q := a.via v
    rw [turn_edge h] at q
    linarith only [q,through x y v,e,b.distance]
  have q : δ y (node G u) = t+len := by
    have q := b.via u
    rw [turn_edge h.symm] at q
    linarith only [q,through x y u,e,a.distance]
  have A := turn_endpoint a h p
  have B := turn_endpoint b h.symm q
  have j := a.span.flip.append (span_pair h) ns len_pos.le (by linarith) A
  refine j.append b.span (add_nonneg ns len_pos.le) nt hp (fun z => ?_)
  exact Joint.extend len_pos ⟨nt,by linarith [len_pos]⟩
    ⟨add_nonneg ns len_pos.le,by linarith⟩ len_lt (A z) (B z).flip

theorem short_span (p : δ x y < π) : Span facing x y (δ x y) := by
  generalize e : δ x y = d at *
  have c := best x y
  rw [e] at c
  cases c with
  | cap => exact (lt_irrefl _ p).elim
  | direct h hs ht a b =>
    subst x y
    exact span_edge h hs ht
  | @cross i j s t a b =>
    by_cases h : i = j
    · subst j
      rw [turn_self,add_zero] at e p ⊢
      exact a.span.flip.append b.span a.range.1 b.range.1 p (turn_shortest a b e)
    by_cases f : G.Adj i j
    · rw [turn_edge f] at e p ⊢
      exact across a b f e p
    simp only [turn,h,f,↓reduceIte] at p
    linarith only [a.range.1,b.range.1,p]

def angularLink (G : SimpleGraph V) : Link (Direction G) where
  angle := δ
  range x y := ⟨δ_nn _ _,δ_le _ _⟩
  symm := δ_comm
  sep := δ_sep
  far x y h z := by
    have e := δ_triangle x z y
    rw [h,δ_comm x z] at e
    have p := cos_le_cos_of_nonneg_of_le_pi (sub_nonneg.mpr (δ_le z y)) (δ_le z x)
      (show π-δ z y ≤ δ z x by linarith)
    rw [cos_pi_sub] at p
    linarith
  near x y _ e t ht := by
    obtain ⟨p,hp⟩ := short_span e t ht
    refine ⟨p,fun z => ?_⟩
    have q := hp z
    unfold Joint facing at q
    rwa [show t+(δ x y-t)=δ x y by ring] at q

theorem link_nodes (G : SimpleGraph V) (i j : V) :
    (angularLink G).angle (node G i) (node G j) = turn G i j := δ_nodes G i j

theorem cos_len : cos len = -(1/2:ℝ) := by
  rw [show len = π-π/3 by unfold len; ring,cos_pi_sub,cos_pi_div_three]

def table (G : SimpleGraph V) (u v : V) : ℝ :=
  if u = v then 0 else if G.Adj u v then 2 else √3

/-- The two-distance table appears on the unit sphere of a CAT(0) cone. -/
theorem realize (G : SimpleGraph V) [Nonempty V] :
    ∃ (X : Type uD) (_ : MetricSpace X), CAT0 X ∧
      ∃ x : V → X, ∀ i j, dist (x i) (x j) = table G i j := by
  let H := Gᶜ
  let o := node H (Classical.arbitrary V)
  let L := angularLink H
  let m := (Cone.comparison L o).metric
  refine ⟨Cone o,m,Cone.cat L o,fun i => Cone.unit o (node H i),fun i j => ?_⟩
  refine (Cone.unit_dist L o (node H i) (node H j)).trans ?_
  change √(2-2*cos ((angularLink H).angle _ _)) = _
  rw [link_nodes]
  by_cases e : i = j
  · subst j; simp [turn_self,table]
  by_cases p : G.Adj i j
  · have k : ¬H.Adj i j := fun q => q.2 p
    simp only [turn,table,e,k,p,↓reduceIte,cos_pi]
    rw [show (2:ℝ)-2*(-1) = (2:ℝ)^2 by norm_num,sqrt_sq (by norm_num)]
  have k : H.Adj i j := ⟨e,p⟩
  rw [turn_edge k,cos_len]
  simp only [table,e,p,↓reduceIte]
  congr 1
  norm_num

end TensorFrontier.Angles
