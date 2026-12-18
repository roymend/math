import Kirby333.Arcs
import Kirby333.Cone

noncomputable section
namespace Kirby333

variable {k : ℕ} {N : Closed3} {p : N.X}

/-- A space with an ordered list of parametrized boundary spheres. -/
structure Region (k : ℕ) where
  X : TopCat.{0}
  face : Fin k → C(Sphere,X)

structure Geometry extends PL where
  /-- A compact oriented region with the indicated full oriented boundary. -/
  oriented : ∀ {k}, Region k → Prop

/-- Fundamental class boundary formula and Hurewicz in degree two. Both regions use the same boundary formula. -/
structure HomologyFacts (D : Geometry) : Prop where
  sphere : Nonempty (ℤ ≃+ H 2 Sphere)
  boundary : ∀ {k} (R : Region k), D.oriented R → ∀ (Z : Type) [TopologicalSpace Z]
    (f : C(R.X,Z)) (o : ℤ ≃+ H 2 Sphere),
    ∑ i, push 2 (f.comp (R.face i)) (o 1) = 0
  hurewicz : ∀ (Z : Type) [TopologicalSpace Z], SimplyConnectedSpace Z →
    ∀ (f : C(Sphere,Z)) (o : ℤ ≃+ H 2 Sphere), push 2 f (o 1) = 0 →
    ∃ z : Z, f.Homotopic (ContinuousMap.const _ z)

variable {B : Body (k+1)} {q : B.X} {D : Geometry}

/-- A thin regular neighborhood of the filled holes joined by a tree.
Face zero of the shell is its outside. Its remaining faces are oriented
as boundary of the original punctured manifold. -/
structure Tube (D : Geometry) (B : Body (k+1)) (q : B.X) (O : Set B.X) where
  shell : Region ((k+1)+1)
  oriented : D.oriented shell
  r : C(shell.X,B.X)
  thin : ∀ x, r x ∈ O
  inner : ∀ i, r.comp (shell.face i.succ) = B.hole i
  exterior : Set B.X
  near : q ∈ interior exterior
  ball : C(Ball,B.M.X)
  quotient : Cover (B.incl.restrict exterior) ball
  seam : ∀ x y, (B.incl.restrict exterior) x = ball y →
    ∃ t, x.val = r (shell.face 0 t) ∧ y = rim t

namespace Tube
variable {O : Set B.X} (S : Tube D B q O)

theorem cover (y : B.M.X) :
    (∃ x ∈ S.exterior, B.incl x = y) ∨ ∃ t, S.ball t = y := by
  rcases S.quotient.cases y with ⟨x,e⟩ | h
  · exact .inl ⟨x.val,x.property,e⟩
  · exact .inr h

theorem paste (Z : TopCat.{0}) (f : C(B.X,Z)) (a : C(Ball,Z))
    (h : a.comp rim = (f.comp S.r).comp (S.shell.face 0)) :
    ∃ w : C(B.M.X,Z), (∀ x ∈ S.exterior, w (B.incl x) = f x) ∧ w.comp S.ball = a := by
  have agree : ∀ x y, B.incl.restrict S.exterior x = S.ball y →
      f.restrict S.exterior x = a y := by
    intro x y e
    obtain ⟨t,ht,rfl⟩ := S.seam x y e
    exact (congrArg f ht).trans (DFunLike.congr_fun h t).symm
  obtain ⟨w,out,inside⟩ := S.quotient.paste _ _ agree
  exact ⟨w,fun x hx => DFunLike.congr_fun out ⟨x,hx⟩,inside⟩

end Tube

def TubeFacts (D : Geometry) : Prop :=
  ∀ {k} {B : Body (k+1)}, D.good B → ∀ {q} (E : Ends B q) (γ : Routes E),
    D.neat E γ → ∀ O : Set B.X, IsOpen O → q ∉ O →
    (∀ i t, B.hole i t ∈ O) → (∀ i t, (γ i t).val ∈ O) → Nonempty (Tube D B q O)

end Kirby333
