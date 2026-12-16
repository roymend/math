import PrimeBounds.Costs

/-!
# Tables and local information

The row names of an array can be tuples, functions, or any finite type.
A view says when two rows give identical indices at a specified site.
Grouping at a larger finite set inserts singleton factors. This lets us
use the same ambient finite set for any finite collection of arrays.
-/
noncomputable section
open OAI.MatrixMultiplication OAI.LinearAlgebra.SpectralBooks
open SiteTensor Filter
open scoped Classical BigOperators
namespace PrimeBounds
variable {K X A B I : Type} [Field K] [MetricSpace X]
variable {P : SpectralPlacementPrices K X}


abbrev View (X A : Type) := X → A → A → Prop

def View.pair (v : View X A) (w : View X B) : View X (A × B) :=
  fun x a b => v x a.1 b.1 ∧ w x a.2 b.2

def Visible (p : I → X) {D : I → Type} (e : A ≃ (∀ i, D i)) : View X A :=
  fun x a b => ∀ i, p i = x → e a i = e b i

/-- The table with its row indices in bijection with all index tuples. -/
structure Grid (I A : Type) where
  dim : I → Type
  finite : ∀ i, Fintype (dim i)
  ix : A ≃ (∀ i, dim i)

attribute [instance] Grid.finite

def Grid.raw (g : Grid I A) (f : A → K) : Raw.{0} I K :=
  ⟨g.dim, g.finite, fun y => f (g.ix.symm y)⟩

def Grid.rep (g : Grid I A) (p : I → X) (v : View X A) : Prop :=
  ∀ i a b, g.ix a i = g.ix b i ↔ v (p i) a b

/-- A tensor price with an explicit account of which indices are local. -/
def Table (P : SpectralPlacementPrices K X) (v : View X A) (f : A → K) (q : ℝ) : Prop :=
  ∀ᶠ S : Finset X in atTop, ∃ g : Grid (↥S) A,
    g.rep Subtype.val v ∧ P.price (g.raw f) Subtype.val = q

theorem table {D : I → Type} [Fintype I] [∀ i, Fintype (D i)]
    (P : SpectralPlacementPrices K X) (p : I → X) (e : A ≃ (∀ i, D i)) (f : A → K) :
    Table P (Visible p e) f (P.price ⟨D,inferInstance,fun y => f (e.symm y)⟩ p) := by
  filter_upwards [eventually_ge_atTop (Finset.univ.image p)] with S hS
  let u (i : I) : S := ⟨p i,hS (Finset.mem_image_of_mem p (Finset.mem_univ _))⟩
  let g : Grid S A := ⟨fun j => ∀ i : {i // u i = j}, D i.val,
    ((⟨D,inferInstance,fun y => f (e.symm y)⟩ : Raw I K).group u).finiteLeg,
    e.trans (groupIndexEquiv u D)⟩
  refine ⟨g,?_,?_⟩
  · intro j a b
    constructor
    · intro h i hi
      exact congrFun h ⟨i,Subtype.ext hi⟩
    · intro h
      funext i
      exact h i.val (congrArg Subtype.val i.property)
  · exact (P.group ⟨D,inferInstance,fun y => f (e.symm y)⟩ u Subtype.val).symm

theorem tablePi (P : SpectralPlacementPrices K X) [Fintype I]
    {D : I → Type} [∀ i, Fintype (D i)] (p : I → X) (f : (∀ i,D i) → K) :
    Table P (fun x a b => ∀ i, p i = x → a i = b i) f (P.price ⟨D,inferInstance,f⟩ p) :=
  table P p (Equiv.refl _) f

def Grid.pair (g : Grid I A) (h : Grid I B) : Grid I (A × B) where
  dim i := g.dim i × h.dim i
  finite := inferInstance
  ix := (g.ix.prodCongr h.ix).trans (Equiv.arrowProdEquivProdArrow I g.dim h.dim).symm

variable {f : A → K} {v : View X A} {q : ℝ}

theorem Table.relabel (h : Table P v f q) (e : B ≃ A) :
    Table P (fun x a b => v x (e a) (e b)) (f ∘ e) q := by
  filter_upwards [h] with S ⟨g,hr,hq⟩
  refine ⟨⟨g.dim,g.finite,e.trans g.ix⟩,fun i a b => hr i (e a) (e b),?_⟩
  simpa [Grid.raw, Function.comp_def] using hq

theorem Table.as (h : Table P v f q) {v' : View X A} {f' : A → K}
    (hv : ∀ x a b, v x a b ↔ v' x a b) (hf : ∀ a, f a = f' a) :
    Table P v' f' q := by
  have e : v = v' := funext fun x => funext fun a => funext fun b => propext (hv x a b)
  rwa [← e,← funext hf]

theorem Grid.nonzero (g : Grid I A) (hf : f ≠ 0) : (g.raw f).coeff ≠ 0 := by
  intro he
  apply hf
  funext x
  have hh : f (g.ix.symm (g.ix x)) = 0 := congrFun he (g.ix x)
  simpa using hh

omit [MetricSpace X] in
theorem eventually_nonempty [Nonempty X] :
    ∀ᶠ S : Finset X in atTop, S.Nonempty := by
  filter_upwards [eventually_ge_atTop ({Classical.arbitrary X} : Finset X)] with S hS
  exact (Finset.singleton_nonempty _).mono hS

theorem Table.pair [Nonempty X] {g : B → K} {w : View X B} {r : ℝ}
    (hf : Table P v f q) (hg : Table P w g r) (nf : f ≠ 0) (ng : g ≠ 0) :
    Table P (View.pair v w) (fun a => f a.1 * g a.2) (q+r) := by
  filter_upwards [hf,hg,eventually_nonempty] with S ⟨a,ha,ea⟩ ⟨b,hb,eb⟩ hs
  have : Nonempty S := hs.to_subtype
  refine ⟨a.pair b, ?_, ?_⟩
  · intro i x y
    exact (Prod.mk.injEq _ _ _ _).to_iff.trans (and_congr (ha i _ _) (hb i _ _))
  · rw [← ea,← eb]
    exact Cost.mul P _ _ _ (a.nonzero nf) (b.nonzero ng)

end PrimeBounds
