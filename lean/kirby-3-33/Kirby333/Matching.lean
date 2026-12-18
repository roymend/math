import Kirby333.Spaces

noncomputable section
namespace Kirby333
open FundamentalGroup

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

abbrev atPoint (f : C(X,Y)) {x : X} {y : Y} (h : f x = y) :=
  FundamentalGroup.mapOfEq f h

theorem pi_comp (f : C(X,Y)) (g : C(Y,Z)) {x : X} {y : Y} {z : Z}
    (e : f x = y) (d : g y = z) :
    atPoint (g.comp f) (show (g.comp f) x = z from (congrArg g e).trans d) =
      (atPoint g d).comp (atPoint f e) := by
  subst y z
  ext t
  simp only [atPoint, MonoidHom.comp_apply, FundamentalGroup.mapOfEq_apply,
    Path.Homotopic.Quotient.cast_rfl_rfl, Path.Homotopic.Quotient.map_comp]

theorem at_refl (f : C(X,Y)) (x : X) :
    atPoint f (rfl : f x = f x) = FundamentalGroup.map f x := by
  ext t
  rw [atPoint, FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
  rfl

def asMap (e : X ≃ₜ Y) : C(X,Y) := ⟨e,e.continuous⟩

def Avoids (f : C(X,Y)) (p : Y) : Prop := ∀ x, f x ≠ p

/-- The origin is an interior point. Reverse means PL and orientation reversing.
These parameters are shared with the geometric charts in Assembly. -/
structure Models where
  origin : ∀ g, Handle g
  reverse : ∀ g, (Handle g ≃ₜ Handle g) → Prop

variable {N : Closed3} {m h g : ℕ}

def based (D : Models) (f : C(Handle g,N.X)) {b : N.X}
    (e : f (D.origin g) = b) (u : Path b N.pt) :
    FundamentalGroup _ (D.origin g) →* Pi N :=
  (fundamentalGroupMulEquivOfPath u).toMonoidHom.comp (atPoint f e)

structure HandleFacts (D : Models) : Prop where
  /-- Handlebody realization, with basepoint fixed. -/
  realize : ∀ g (e : FundamentalGroup _ (D.origin g) ≃* FundamentalGroup _ (D.origin g)),
    ∃ (φ : Handle g ≃ₜ Handle g) (_ : D.reverse g φ)
      (d : φ (D.origin g) = D.origin g), atPoint (asMap φ) d = e.toMonoidHom
  /-- Graph classification with the point-deletion isomorphism in dimension 3. -/
  classify : ∀ (N : Closed3) (p : N.X) g (a b : C(Handle g,N.X)),
    Avoids a p → Avoids b p → ∀ {x y : N.X} (ea : a (D.origin g) = x)
    (eb : b (D.origin g) = y) (u : Path x N.pt) (v : Path y N.pt),
    based D a ea u = based D b eb v →
    ∃ H : a.Homotopy b, ∀ t, H t ≠ p
  /-- Based graph realization, also in a punctured three-manifold. -/
  graph : ∀ (N : Closed3) (p b : N.X), b ≠ p → ∀ g (v : Handle g)
    (a : FundamentalGroup _ v →* Pi N) (u : Path b N.pt),
    ∃ (f : C(Handle g,N.X)) (d : f v = b), Avoids f p ∧
      (fundamentalGroupMulEquivOfPath u).toMonoidHom.comp (atPoint f d) = a

def Label (D : Models) (s : Free m →* Pi N) (f : C(Handle (m+h),N.X)) : Prop :=
  ∃ (b : N.X) (d : f (D.origin _) = b) (u : Path b N.pt)
    (e : Both m h ≃* FundamentalGroup _ (D.origin (m+h))),
    ((based D f d u).comp e.toMonoidHom).comp (first m h) = s

theorem label_surj {D : Models} {s : Free m →* Pi N} (hs : Function.Surjective s)
    {f : C(Handle (m+h),N.X)} (l : Label D s f) :
    Function.Surjective (FundamentalGroup.map f (D.origin _)) := by
  obtain ⟨b, d, u, e, he⟩ := l
  subst b
  unfold based at he
  rw [at_refl] at he
  intro y
  obtain ⟨x,hx⟩ := onto_of_first hs he (fundamentalGroupMulEquivOfPath u y)
  exact ⟨e x, (fundamentalGroupMulEquivOfPath u).injective hx⟩

theorem matching {D : Models} (F : HandleFacts D) {s : Free m →* Pi N}
    (hs : Function.Surjective s) {p : N.X} {a b : C(Handle (m+h),N.X)}
    (ha : Avoids a p) (hb : Avoids b p) (la : Label D s a) (lb : Label D s b) :
    ∃ (φ : Handle (m+h) ≃ₜ Handle (m+h)) (_ : D.reverse _ φ)
      (H : a.Homotopy (b.comp (asMap φ))), ∀ t, H t ≠ p := by
  obtain ⟨x, dx, u, A, hA⟩ := la
  obtain ⟨y, dy, v, B, hB⟩ := lb
  obtain ⟨e, he⟩ := align s hs _ _ hA hB
  let r := A.symm.trans (e.trans B)
  obtain ⟨φ, rev, d, hr⟩ := F.realize _ r
  refine ⟨φ, rev, F.classify N p _ a _ ha (fun t => hb (φ t)) dx
    ((congrArg b d).trans dy) u v ?_⟩
  unfold based
  rw [pi_comp (asMap φ) b d dy, hr]
  ext z
  obtain ⟨w, rfl⟩ := A.surjective z
  change (based D a dx u) (A w) = (based D b dy v) (r (A w))
  have t : r (A w) = B (e w) := by simp [r]
  rw [t]
  exact (he w).symm

end Kirby333
