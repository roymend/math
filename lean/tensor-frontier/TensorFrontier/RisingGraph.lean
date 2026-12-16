import TensorFrontier.WordBalls

/-!
# A finite bipartite graph with arbitrarily large girth

The vertices on each side are permutations of the finite word ball.
The three matchings act on the images of the words. At any chosen
start, follow the preimage of the empty word to obtain a height.
This avoids invoking an external large-girth existence theorem.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic

namespace Girth
variable {g : ℕ} {X V : Type}

abbrev Site (X : Type) := Bool × X

structure Plug (X : Type) where
  origin : X
  link : Letter → Perm X
  zero : link 0 = Equiv.refl X

namespace Plug

def step (D : Plug X) (z : Site X) (i : Letter) : Site X :=
  if z.1 then (false,D.link i z.2) else (true,(D.link i).symm z.2)

theorem invert (D : Plug X) (z : Site X) (i : Letter) :
    D.step (D.step z i) i = z := by
  obtain ⟨b,x⟩ := z
  cases b <;> simp [step]

theorem cross (D : Plug X) (z : Site X) (i : Letter) : (D.step z i).1 = !z.1 := by
  cases z with | mk b x => cases b <;> rfl

def Simple (D : Plug X) := ∀ z, Function.Injective (D.step z)

def Rising (D : Plug X) (g : ℕ) :=
  ∀ v : Site X, ∃ h : Site X → ℕ, h v = 0 ∧
    (∀ i, h (D.step v i) = 1) ∧
    ∀ z i j, i ≠ j → h z < g →
      h (D.step z i) = h z+1 ∨ h (D.step z j) = h z+1

end Plug

namespace Words

abbrev State (g : ℕ) := Perm (Word g)

def link (g : ℕ) (i : Letter) : Perm (State g) :=
  ⟨fun x => (x.trans (turn g i)).trans (turn g 0),
   fun x => (x.trans (turn g 0)).trans (turn g i),
   by intro x; ext w : 1; simp only [trans_apply,pair],
   by intro x; ext w : 1; simp only [trans_apply,pair]⟩

def graph (g : ℕ) : Plug (State g) where
  origin := Equiv.refl _
  link := link g
  zero := by
    ext x w : 2
    change turn g 0 (turn g 0 (x w)) = x w
    rw [pair]

def view (z : Site (State g)) : State g :=
  if z.1 then z.2 else z.2.trans (turn g 0)

theorem motion (z : Site (State g)) (i : Letter) (w : Word g) :
    view ((graph g).step z i) w = turn g i (view z w) := by
  obtain ⟨b,x⟩ := z
  cases b
  · rfl
  · exact pair 0 _

theorem simple (pos : 0 < g) : (graph g).Simple := by
  intro z i j eq
  have e := congrArg (fun v => (view v ((view z).symm empty)).val) eq
  simpa only [motion, apply_symm_apply, first pos, List.cons.injEq, and_true] using e

theorem rising (pos : 0 < g) : (graph g).Rising g := by
  intro v
  let a := (view v).symm empty
  refine ⟨fun z => (view z a).val.length,?_,?_,?_⟩
  · simp only [a, Equiv.apply_symm_apply]
    rfl
  · intro i
    simp [motion,a,first pos]
  · intro z i j diff lt
    have h : (view z a).val.head? ≠ some i ∨ (view z a).val.head? ≠ some j := by
      exact or_iff_not_imp_left.mpr (fun e f => diff (Option.some.inj ((not_not.mp e).symm.trans f)))
    rcases h with hi|hj
    · left
      simp only [motion,grow i _ lt hi,List.length_cons]
    · right
      simp only [motion,grow j _ lt hj,List.length_cons]

end Words

end Girth

end TensorFrontier.Cubic
