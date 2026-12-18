import Kirby333.Results

/-! Primary statements with the required hypotheses exposed. -/
namespace Kirby333

/-- Supply a coherent interpretation of the PL predicates and textbook
facts. This is an explicit premise, never a new Lean axiom. -/
def GeometricInputs : Prop := ∃ D : Geometry, Inputs D

theorem counterexample (h : GeometricInputs) (S : Sums) (exampleY : BZ) :
    ¬ GenusMonotonicity := by
  obtain ⟨_,J⟩ := h
  exact negative J S exampleY

theorem stable_genus (h : GeometricInputs) (S : Sums) (L : LowerInputs)
    (Y : Closed3) (P : Powers Y) :
    Filter.Tendsto (fun k : ℕ => (least (P.term k) : ℝ) / k) Filter.atTop
      (nhds (rank Y : ℝ)) := by
  obtain ⟨_,J⟩ := h
  exact stable J S L P

end Kirby333
