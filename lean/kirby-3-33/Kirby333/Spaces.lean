import Kirby333.Rank

/-! Spaces, degree, genus and powers. All spaces here are small. -/
noncomputable section
open CategoryTheory AlgebraicTopology
namespace Kirby333

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev Sphere := ↥(Metric.sphere (0 : E) 1)
abbrev Ball := ↥(Metric.closedBall (0 : E) 1)

def homology (n : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} ℤ :=
  (singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)

abbrev H (n : ℕ) (X : Type) [TopologicalSpace X] :=
  ↥((homology n).obj (TopCat.of X))

def push (n : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x : H n X) : H n Y := (homology n).map (TopCat.ofHom f) x

/-- Choosing a generator of top homology chooses an orientation. -/
abbrev Orientation (X : Type) [TopologicalSpace X] := ℤ ≃+ H 3 X

structure Closed3 where
  X : TopCat.{0}
  charts : ChartedSpace E X
  compact : CompactSpace X
  haus : T2Space X
  paths : PathConnectedSpace X
  orientable : Nonempty (Orientation X)
  pt : X
  fg : Group.FG (FundamentalGroup X pt)

attribute [instance] Closed3.compact Closed3.haus Closed3.paths Closed3.fg

abbrev Pi (M : Closed3) := FundamentalGroup M.X M.pt
def rank (M : Closed3) := Group.rank (Pi M)

/-- Orientations are chosen existentially, as in the orientable formulation. -/
def DegreeOne (M N : Closed3) : Prop :=
  ∃ (f : C(M.X, N.X)) (a : Orientation M.X) (b : Orientation N.X),
    push 3 f (a 1) = b 1

theorem identity (M : Closed3) : DegreeOne M M := by
  obtain ⟨a⟩ := M.orientable
  refine ⟨ContinuousMap.id _, a, a, ?_⟩
  unfold push
  rw [TopCat.ofHom_id, CategoryTheory.Functor.map_id]
  rfl

/-- A rectangular disk with g disjoint open unit disks removed, thickened by I. -/
def plate (g : ℕ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ 4 * (g : ℝ) + 2 ∧ |p.2| ≤ 2 ∧
    ∀ i : Fin g, 1 ≤ (p.1 - (4 * (i.val : ℝ) + 2))^2 + p.2^2}

abbrev Handle (g : ℕ) := ↥(plate g) × unitInterval

def Split (M : Closed3) (g : ℕ) : Prop :=
  ∃ l r : C(Handle g, M.X), Function.Injective l ∧ Function.Injective r ∧
    Set.range l ∪ Set.range r = Set.univ ∧
    Disjoint (interior (Set.range l)) (interior (Set.range r))

def genus (M : Closed3) := sInf {g | Split M g}

def GenusMonotonicity : Prop := ∀ M N : Closed3, DegreeOne M N → genus N ≤ genus M

def candidates (N : Closed3) : Set ℕ := {g | ∃ M, DegreeOne M N ∧ genus M = g}
def least (N : Closed3) := sInf (candidates N)

theorem attained (N : Closed3) : ∃ M, DegreeOne M N ∧ genus M = least N :=
  Nat.sInf_mem (s := candidates N) ⟨genus N, N, identity N, rfl⟩

/-- Complement of the open interior of an embedded ball. For connected sums
we require a collared ball by asking for an embedding of a larger open ball. -/
abbrev ChartBall := ↥(Metric.ball (0 : E) 2)
def deleted {X : Type} [TopologicalSpace X] (b : C(ChartBall, X)) : Set X :=
  (b '' {x | ‖x.val‖ < 1})ᶜ

def IsSum (A B N : Closed3) : Prop :=
  ∃ (a : C(ChartBall, A.X)) (b : C(ChartBall, B.X))
    (i : C(↥(deleted a), N.X)) (j : C(↥(deleted b), N.X)),
    Topology.IsEmbedding a ∧ Topology.IsEmbedding b ∧
    Function.Injective i ∧ Function.Injective j ∧
    Set.range i ∪ Set.range j = Set.univ ∧
    Disjoint (interior (Set.range i)) (interior (Set.range j))

/-- Either gluing sign is allowed. Index zero plays no role. -/
structure Powers (Y : Closed3) where
  term : ℕ → Closed3
  one : term 1 = Y
  step : ∀ k, 0 < k → IsSum (term k) Y (term (k+1))

/-- Classical numerical inputs, separated so that the finite counterexample
does not require the rank lower bound for maps of degree one. -/
structure Sums : Prop where
  exist : ∀ Y : Closed3, Nonempty (Powers Y)
  add : ∀ A B N, IsSum A B N → genus N = genus A + genus B
  vanKampen : ∀ A B N, IsSum A B N → Nonempty (Monoid.Coprod (Pi A) (Pi B) ≃* Pi N)

def BZ : Prop := ∃ Y : Closed3, rank Y = 2 ∧ genus Y = 3

structure LowerInputs : Prop where
  grushko : Grushko
  splits : ∀ M : Closed3, ∃ g, Split M g
  generators_of_split : ∀ (M : Closed3) (g : ℕ), Split M g →
    ∃ f : Free g →* Pi M, Function.Surjective f
  covers : ∀ M N : Closed3, DegreeOne M N → ∃ f : Pi M →* Pi N, Function.Surjective f

theorem lower (L : LowerInputs) (N : Closed3) : rank N ≤ least N := by
  obtain ⟨M, h, e⟩ := attained N
  obtain ⟨f, hf⟩ := L.covers M N h
  have hM : Split M (genus M) := Nat.sInf_mem (s := {g | Split M g}) (L.splits M)
  obtain ⟨g,hg⟩ := L.generators_of_split M _ hM
  rw [← e]
  exact (Group.rank_le_of_surjective f hf).trans (from_free g hg)

theorem rank_bound (S : Sums) {Y : Closed3} (P : Powers Y) (k : ℕ) (hk : 0 < k) :
    rank (P.term k) ≤ k * rank Y := by
  induction k, hk using Nat.le_induction with
  | base => simp [P.one]
  | succ k hk ih =>
    obtain ⟨e⟩ := S.vanKampen _ _ _ (P.step k hk)
    rw [Nat.succ_mul]
    exact (rank_sum_le e).trans (Nat.add_le_add_right ih _)

theorem rank_add (S : Sums) (L : LowerInputs) (A B N) (h : IsSum A B N) :
    rank N = rank A + rank B := by
  obtain ⟨e⟩ := S.vanKampen _ _ _ h
  exact le_antisymm (rank_sum_le e) (L.grushko _ _ _ e)

theorem additive {Y : Closed3} (P : Powers Y) (a : Closed3 → ℕ)
    (h : ∀ A B N, IsSum A B N → a N = a A + a B) (k : ℕ) (hk : 0 < k) :
    a (P.term k) = k * a Y := by
  induction k, hk using Nat.le_induction with
  | base => simp [P.one]
  | succ k hk ih => rw [h _ _ _ (P.step k hk), ih, Nat.succ_mul]

end Kirby333
