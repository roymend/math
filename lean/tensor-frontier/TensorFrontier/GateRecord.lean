import TensorFrontier.Stopping
import TensorFrontier.SlotLinear

/-!
# One product per gate in each ordered partition

The induction retains a list of child polynomials. The claim applies
to any larger list, so a shared gate has the same index in the two
subcomputations and never needs to be paid for twice.
-/
noncomputable section
open Finset MvPolynomial OAI OAI.Hierarchy OAI.Computability.VPVNP
open OAI.Computability.BorderVNP ABPFirstCut
open scoped Classical BigOperators
namespace TensorFrontier.Robust

variable {F K I H σ : Type} [Field F] [Field K] {t s d : ℕ}
  {o : I → H} {U V S T : Finset H} {p q : MvPolynomial σ K}

namespace Tables
variable [Fintype H] [DecidableEq H] {v : H → ℝ}
  (A : Tables K σ o t) {P : Fin s → PairPolys σ K} {n : ℕ}

theorem read_ready (cap : ∀ h, v h ≤ 1/2) (g : Program K σ n)
    (h : ∀ i, A.Ready v P (g.run C X i)) (x : Ref K σ n) :
    A.Ready v P (x.read C X (g.run C X)) := by
  cases x with
  | const c => exact ready_scalar _
  | var i => exact ready_input cap _
  | gate i => exact h i

theorem record (cap : ∀ h, v h ≤ 1/2) (g : Program K σ n) :
    ∃ R : Fin n → PairPolys σ K, ∀ {s : ℕ} (P : Fin s → PairPolys σ K),
      Set.range R ⊆ Set.range P → ∀ i, A.Ready v P (g.run C X i) := by
  induction g with
  | nil => exact ⟨Fin.elim0,fun _ _ i => Fin.elim0 i⟩
  | @snoc n g op x y ih =>
    obtain ⟨R,hR⟩ := ih
    let a := x.read C X (g.run C X)
    let b := y.read C X (g.run C X)
    refine ⟨Fin.lastCases (a,b) R,?_⟩
    intro s P sub
    have le : Set.range R ⊆ Set.range P := by
      rintro _ ⟨i,rfl⟩
      exact sub ⟨i.castSucc,by simp⟩
    have now : (a,b) ∈ Set.range P := sub ⟨Fin.last n,by simp⟩
    have old := hR P le
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Program.run,Fin.lastCases_last]
      have ha := A.read_ready cap g old x
      have hb := A.read_ready cap g old y
      cases op with
      | add => exact ha.add hb
      | sub => exact ha.sub hb
      | mul => exact ha.mul hb now
    · simpa only [Program.run,Fin.lastCases_castSucc] using old j

theorem ready (cap : ∀ h, v h ≤ 1/2) (small : circuitSize p ≤ s) :
    ∃ P : Fin s → PairPolys σ K, A.Ready v P p := by
  obtain ⟨n,le,⟨g,x⟩,rfl⟩ := circuitSize_le_iff.mp small
  obtain ⟨R,hR⟩ := A.record cap g
  let P (i : Fin s) := if h : i.val < n then R ⟨i.val,h⟩ else (0,0)
  have sub : Set.range R ⊆ Set.range P := by
    rintro _ ⟨i,rfl⟩
    exact ⟨Fin.castLE le i,by simp [P,i.isLt]⟩
  exact ⟨P,A.read_ready cap g (hR P sub) x⟩

end Tables

end TensorFrontier.Robust
