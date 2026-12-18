import Kirby333.Paths
import Kirby333.Blocks

noncomputable section
namespace Kirby333
open Filter Topology

variable {k : ℕ} {N : Closed3} {p : N.X}

/-- A simply connected open neighborhood of the central punctured sphere. -/
structure Window (N : Closed3) (p : N.X) where
  U : Set N.X
  op : IsOpen U
  miss : p ∉ U
  paths : PathConnectedSpace U
  simple : SimplyConnectedSpace U

attribute [instance] Window.paths

def Window.inc (W : Window N p) : C(↥W.U,N.X) := ⟨Subtype.val,continuous_subtype_val⟩

def Window.into (W : Window N p) : C(↥W.U,Away p) :=
  intoAway W.inc fun x e => W.miss (Eq.subst (motive := fun y => y ∈ W.U) e x.property)

def Window.bridge (W : Window N p) (x y : Away p) (hx : x.val ∈ W.U)
    (hy : y.val ∈ W.U) : Path x y :=
  ((PathConnectedSpace.somePath (⟨x.val,hx⟩ : W.U) ⟨y.val,hy⟩).map
    W.into.continuous).cast (Subtype.ext rfl) (Subtype.ext rfl)

theorem Window.bridge_mem (W : Window N p) (x y : Away p) (hx : x.val ∈ W.U)
    (hy : y.val ∈ W.U) (t : unitInterval) : (W.bridge x y hx hy t).val ∈ W.U :=
  (PathConnectedSpace.somePath (⟨x.val,hx⟩ : W.U) ⟨y.val,hy⟩ t).property

/-- Parameterize the ends on consecutive components, using two distinct
points on each intermediate sphere. -/
structure Ends (B : Body (k+1)) (q : B.X) where
  inPt : Sphere
  outPt : Sphere
  different : inPt ≠ outPt
  off : ∀ i t, B.hole i t ≠ q

variable {B : Body (k+1)} {q : B.X}

def Ends.start (E : Ends B q) (i : Fin k) : Away q :=
  ⟨B.hole i.castSucc E.outPt, E.off _ _⟩
def Ends.stop (E : Ends B q) (i : Fin k) : Away q :=
  ⟨B.hole i.succ E.inPt,E.off _ _⟩

abbrev Routes (E : Ends B q) := ∀ i, Path (E.start i) (E.stop i)

/-- All arcs properly PL embedded and pairwise disjoint. -/
structure PL extends Charts where
  neat : ∀ {k} {B : Body (k+1)} {q : B.X} (E : Ends B q), Routes E → Prop

structure ArcFacts (D : PL) : Prop where
  haus : ∀ {k} (B : Body k), D.good B → T2Space B.X
  endpoints : ∃ a b : Sphere, a ≠ b
  connected : ∀ {k} (B : Body k), D.good B → ∀ q : B.X, PathConnectedSpace (Away q)
  generalPosition : ∀ {k} {B : Body (k+1)}, D.good B → ∀ {q} (E : Ends B q) (α : Routes E),
    ∃ γ : Routes E, D.neat E γ ∧ ∀ i, (γ i).Homotopic (α i)
  /-- Relative HEP for the union of the arcs and boundary. Apply it off
  a small ball about q, fixing that ball and the boundary spheres. -/
  hep : ∀ {k} {B : Body (k+1)}, D.good B → ∀ {q} (E : Ends B q)
    (γ : Routes E), D.neat E γ → ∀ (Z : TopCat.{0}) (a : C(Away q,Z))
    (β : ∀ i, Path (a (E.start i)) (a (E.stop i))),
    (∀ i, ((γ i).map a.continuous).Homotopic (β i)) →
    ∃ a' : C(Away q,Z), (∀ i t, a' (γ i t) = β i t) ∧
      (∀ i t, a' ⟨B.hole i t,E.off i t⟩ = a ⟨B.hole i t,E.off i t⟩) ∧
      ∃ V : Set B.X, IsOpen V ∧ q ∈ V ∧ ∀ x : Away q, x.val ∈ V → a' x = a x

section
variable {X Y : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]

/-- Restore the map near the protected point. -/
theorem restore (f : C(X,Y)) {q : X} (g : C(Away q,Y))
    (V : Set X) (o : IsOpen V) (hq : q ∈ V) (h : ∀ x : Away q, x.val ∈ V → g x = f x.val) :
    ∃ f' : C(X,Y), Set.EqOn f' f V ∧ ∀ x : Away q, f' x.val = g x := by
  classical
  let F : X → Y := fun x => if e : x ≠ q then g ⟨x,e⟩ else f x
  have e : ∀ x : Away q, F x.val = g x := fun x => by simp [F,x.property]
  have a : Set.EqOn F f V := by
    intro x hx
    by_cases b : x ≠ q
    · exact (e ⟨x,b⟩).trans (h ⟨x,b⟩ hx)
    · simp [F,b]
  have op : IsOpen {x | x ≠ q} := isClosed_singleton.isOpen_compl
  have c : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases b : x ≠ q
    · apply (op.isOpenEmbedding_subtypeVal.continuousAt_iff (g := F) (x := ⟨x,b⟩)).mp
      exact (g.continuous.continuousAt).congr (Eventually.of_forall fun y => (e y).symm)
    · have eq := not_ne_iff.mp b
      subst x
      exact f.continuous.continuousAt.congr ((eventually_mem_set.mpr (o.mem_nhds hq)).mono fun _ ht => (a ht).symm)
  exact ⟨⟨F,c⟩,a,e⟩
end

variable {D : PL}

/-- The map on the punctured manifold after moving the arcs into U. -/
theorem steer (J : ArcFacts D) (good : D.good B) (W : Window N p)
    (f : C(B.X,N.X)) (u : ∀ x, f x = p → x = q) (fq : f q = p)
    (boundary : ∀ i t, f (B.hole i t) ∈ W.U)
    (onto : ∃ b, Function.Surjective (FundamentalGroup.map (omitPoint f u) b)) :
    ∃ (E : Ends B q) (γ : Routes E) (g : C(B.X,N.X)), D.neat E γ ∧
      (∀ i t, g (γ i t).val ∈ W.U) ∧ (∀ i, g.comp (B.hole i) = f.comp (B.hole i)) ∧
      (∀ x, g x = p → x = q) ∧ ∃ V : Set B.X, IsOpen V ∧ q ∈ V ∧ Set.EqOn g f V := by
  let _ := J.haus B good
  let _ := J.connected B good q
  obtain ⟨a,b,ne⟩ := J.endpoints
  let E : Ends B q := ⟨a,b,ne,fun i t e => W.miss (Eq.subst (motive := fun y => y ∈ W.U) ((congrArg f e).trans fq) (boundary i t))⟩
  let F := omitPoint f u
  let β := fun i => W.bridge (F (E.start i)) (F (E.stop i))
    (boundary i.castSucc b) (boundary i.succ a)
  obtain ⟨z,hz⟩ := onto
  choose α hα using fun i => prescribe F hz _ _ (β i)
  obtain ⟨γ,neat,hγ⟩ := J.generalPosition good E α
  obtain ⟨a',onArc,onHole,V,o,hq,near⟩ := J.hep good E γ neat (TopCat.of (Away p)) F β
    (fun i => ((hγ i).map F).trans (hα i))
  obtain ⟨g,fix,away⟩ := restore f ((forgetPt p).comp a') V o hq
    (fun x hx => congrArg Subtype.val (near x hx))
  refine ⟨E,γ,g,neat,?_,?_,?_,V,o,hq,fix⟩
  · intro i t
    rw [away, ContinuousMap.comp_apply, onArc]
    exact W.bridge_mem _ _ _ _ _
  · intro i
    ext t
    exact (away ⟨_,E.off i t⟩).trans (congrArg Subtype.val (onHole i t))
  · intro x e
    by_contra hx
    exact (a' ⟨x,hx⟩).property ((away ⟨x,hx⟩).symm.trans e)

end Kirby333
