import Kirby333.Spaces

noncomputable section
namespace Kirby333

variable {X Y Z W : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace W]

def either (i : C(X,Z)) (j : C(Y,Z)) : C(X ⊕ Y,Z) :=
  ⟨Sum.elim i j,i.continuous.sumElim j.continuous⟩

/-- Two embedded subspaces, with the final topology on the union. -/
structure Cover (i : C(X,Z)) (j : C(Y,Z)) : Prop where
  fst : Function.Injective i
  snd : Function.Injective j
  quotient : Topology.IsQuotientMap (either i j)

theorem Cover.paste {i : C(X,Z)} {j : C(Y,Z)} (p : Cover i j)
    (a : C(X,W)) (b : C(Y,W)) (agree : ∀ x y, i x = j y → a x = b y) :
    ∃ c : C(Z,W), c.comp i = a ∧ c.comp j = b := by
  have dep : Function.FactorsThrough (either a b) (either i j) := by
    rintro (x|x) (y|y) e
    · exact congrArg a (p.fst e)
    · exact agree _ _ e
    · exact (agree _ _ e.symm).symm
    · exact congrArg b (p.snd e)
  have t := p.quotient.lift_comp (either a b) dep
  exact ⟨_, ContinuousMap.ext fun x => DFunLike.congr_fun t (.inl x),
    ContinuousMap.ext fun x => DFunLike.congr_fun t (.inr x)⟩

theorem Cover.cases {i : C(X,Z)} {j : C(Y,Z)} (p : Cover i j) (z : Z) :
    (∃ x, i x = z) ∨ (∃ y, j y = z) := by
  obtain ⟨x|y,h⟩ := p.quotient.surjective z
  · exact .inl ⟨x,h⟩
  · exact .inr ⟨y,h⟩

end Kirby333
