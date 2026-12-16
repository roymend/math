import PrimeBounds.Backprop
import PrimeBounds.Variation

/-! # Producing all partial derivatives with at most twice the original extra cost -/
noncomputable section
open scoped Classical BigOperators
open MvPolynomial
namespace PrimeBounds
namespace Circuit
variable {K I F : Type} [Field K] [Field F]

namespace Solve
open Circuit


abbrev start (K I : Type) [Field K] := initial (still K I)
def grad (x : RF K I) (i : I) : RF K I := partialD i x

theorem coeffs (K I : Type) [Field K] : Coeffs (still K I) (start K I) :=
  ⟨.inl zero_still,one_still,minus_still,Set.subset_union_left⟩

theorem diff (K I : Type) [Field K] : Differential (still K I) grad := by
  constructor
  · intro a ha x y
    funext i
    simp [grad,partial_mul,partial_still ha]
  · intro x y
    funext i
    simp only [grad,partial_mul, Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring

theorem discharge {n : ℕ} {W T : Set (RF K I)} {v : I → RF K I}
    (b : Back grad (start K I) T v)
    (r : Run (still K I) (start K I) n W) (hw : T ⊆ W) (i : I) :
    ∃ W', Run (still K I) (start K I) n W' ∧ W ⊆ W' ∧ v i ∈ W' := by
  induction b generalizing W with
  | zero => exact ⟨W,r,Set.Subset.rfl,r.subset (coeffs K I).zero⟩
  | @atom x a hx ha =>
    refine ⟨W,r,Set.Subset.rfl,?_⟩
    change a * partialD i x ∈ W
    rcases hx with h|⟨j,rfl⟩
    · rw [partial_still h,mul_zero]
      exact r.subset (coeffs K I).zero
    · rw [partial_input]
      split
      · rw [mul_one]; exact hw ha
      · rw [mul_zero]; exact r.subset (coeffs K I).zero
  | add _ _ ih ik =>
    obtain ⟨W₁,r₁,h₁,ha⟩ := ih r hw
    obtain ⟨W₂,r₂,h₂,hb⟩ := ik r₁ (hw.trans h₁)
    exact ⟨_,addStep r₂ (coeffs K I) (h₂ ha) hb,(h₁.trans h₂).trans (Set.subset_insert ..),.inl rfl⟩

theorem discharge_all {n : ℕ} {T : Set (RF K I)} {v : I → RF K I}
    (b : Back grad (start K I) T v)
    (r : Run (still K I) (start K I) n T) (S : Finset I) :
    ∃ W, Run (still K I) (start K I) n W ∧ T ⊆ W ∧ ∀ i ∈ S, v i ∈ W := by
  induction S using Finset.induction_on with
  | empty => exact ⟨_,r,Set.Subset.rfl,by simp⟩
  | insert i S _ ih =>
    obtain ⟨W,u,h,e⟩ := ih
    obtain ⟨W',u',h',hi⟩ := discharge b u h i
    refine ⟨_,u',h.trans h',?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hi
    · exact h' (e _ hj)

theorem reverse [Fintype I] {n : ℕ} {T : Set (RF K I)} {x : RF K I}
    (h : Run (still K I) (start K I) n T) (hx : x ∈ T) :
    ∃ (W : Set (RF K I)) (l : ℕ), Run (still K I) (start K I) l W ∧
      l ≤ 3*n ∧ ∀ i, partialD i x ∈ W := by
  have c := coeffs K I
  have b : Back grad T T (grad x) := by
    simpa using (Back.atom (d:=grad) hx (h.subset (c.sub c.one)))
  obtain ⟨U,l,u,_,hl,b'⟩ := reverse_accumulate h c (diff K I) h Set.Subset.rfl b
  obtain ⟨W,r,_,e⟩ := discharge_all b' u Finset.univ
  exact ⟨W,l,r,by omega,fun i => e _ (Finset.mem_univ i)⟩

theorem negativeRatios {n : ℕ} {U : Set (RF K I)} {y : RF K I} {J : Type}
    (r : Run (still K I) (start K I) n U) (hy : y ∈ U) (h : y ≠ 0)
    (x : J → RF K I) (hx : ∀ j, x j ∈ U) (S : Finset J) :
    ∃ W, Run (still K I) (start K I) (n+S.card) W ∧ U ⊆ W ∧ ∀ j ∈ S, -(x j/y) ∈ W := by
  induction S using Finset.induction_on with
  | empty => exact ⟨_,by simpa,Set.Subset.rfl,by simp⟩
  | insert i S hi ih =>
    obtain ⟨W,u,hU,e⟩ := ih
    have d := u.div (hU (hx i)) (hU hy) h
    have w : Run (still K I) (start K I) (n+S.card+1)
        (insert (-(x i/y)) (insert (x i/y) W)) := by
      simpa using d.lin (coeffs K I).neg (d.subset (coeffs K I).zero) (Set.mem_insert ..)
    rw [Finset.card_insert_of_notMem hi,← Nat.add_assoc]
    refine ⟨_,w,fun _ h => .inr (.inr (hU h)),?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact .inl rfl
    · exact .inr (.inr (e _ hj))

end Solve
end Circuit
end PrimeBounds
