import Kirby333.Assembly

/-! Lifting prescribed path classes, without any lifting assumption on maps. -/
noncomputable section
namespace Kirby333

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

abbrev Away (x : X) := {z : X // z ≠ x}
def forgetPt (x : X) : C(Away x,X) := ⟨Subtype.val,continuous_subtype_val⟩

def omitPoint (f : C(X,Y)) {p : Y} {q : X} (u : ∀ x, f x = p → x = q) :
    C(Away q, Away p) :=
  ⟨fun x => ⟨f x.val, fun h => x.property (u _ h)⟩,
    (f.continuous.comp continuous_subtype_val).subtype_mk _⟩

def intoAway (f : C(X,Y)) {p : Y} (h : Avoids f p) : C(X,Away p) :=
  ⟨fun t => ⟨f t,h t⟩,f.continuous.subtype_mk _⟩

def PunctureFact : Prop := ∀ (N : Closed3) (p : N.X) (x : Away p),
  Function.Injective (FundamentalGroup.map (forgetPt p) x)

theorem pi_apply (r : C(Z,X)) (f : C(X,Y)) (z : Z) (v : FundamentalGroup Z z) :
    FundamentalGroup.map (f.comp r) z v =
      FundamentalGroup.map f (r z) (FundamentalGroup.map r z v) :=
  Path.Homotopic.Quotient.map_comp

/-- Surjectivity survives deletion of a point when a generating subspace
avoids it. Only injectivity on the target side is needed. -/
theorem still_onto (V : PunctureFact) {N : Closed3} {p : N.X} {q : X}
    (f : C(X,N.X)) (u : ∀ x, f x = p → x = q)
    (r : C(Z,X)) (h : Avoids r q) (z : Z)
    (hr : Function.Surjective (FundamentalGroup.map (f.comp r) z)) :
    Function.Surjective (FundamentalGroup.map (omitPoint f u) (intoAway r h z)) := by
  intro y
  let a := intoAway r h
  let b := omitPoint f u
  obtain ⟨t,ht⟩ := hr (FundamentalGroup.map (forgetPt p) (b (a z)) y)
  refine ⟨FundamentalGroup.map a z t, V N p (b (a z)) ?_⟩
  rw [← pi_apply a b]
  exact (pi_apply (b.comp a) (forgetPt p) z t).symm.trans ht

open Path.Homotopic.Quotient

theorem mapped_trans {x y z : X} (a : Path.Homotopic.Quotient x y)
    (b : Path.Homotopic.Quotient y z) (f : C(X,Y)) :
    (a.trans b).map f = (a.map f).trans (b.map f) := by
  obtain ⟨a,rfl⟩ := mk_surjective a
  obtain ⟨b,rfl⟩ := mk_surjective b
  rw [← mk_trans, ← mk_map, Path.map_trans, mk_trans, mk_map, mk_map]

/-- Insert a loop at a single fixed basepoint to correct any path. -/
theorem prescribe [PathConnectedSpace X] (f : C(X,Y)) {b : X}
    (onto : Function.Surjective (FundamentalGroup.map f b))
    (x y : X) (β : Path (f x) (f y)) :
    ∃ α : Path x y, (α.map f.continuous).Homotopic β := by
  let a := mk (PathConnectedSpace.somePath x b)
  let c := mk (PathConnectedSpace.somePath b y)
  let loop := (a.map f).symm.trans ((mk β).trans (c.map f).symm)
  obtain ⟨δ,hδ⟩ := onto (FundamentalGroup.fromPath loop)
  have d : (FundamentalGroup.toPath δ).map f = loop := hδ
  obtain ⟨α,hα⟩ := mk_surjective (a.trans ((FundamentalGroup.toPath δ).trans c))
  refine ⟨α,Path.Homotopic.Quotient.exact ?_⟩
  rw [mk_map, hα, mapped_trans, mapped_trans, d]
  unfold loop
  rw [trans_assoc, trans_assoc, symm_trans, trans_refl, ← trans_assoc, trans_symm, refl_trans]

end Kirby333
