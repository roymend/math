import TensorFrontier.PortEvaluation

/-!
# Ordered three-way partitions from a signed measure on the slots

A multiplication stops when both factors first have weight at most
one half. The remaining context may be an arbitrary function of the
other slots. The weights of individual slots may be negative.
-/
noncomputable section
open Finset MvPolynomial OAI OAI.Hierarchy OAI.Computability.VPVNP
open OAI.Computability.BorderVNP ABPFirstCut
open scoped Classical BigOperators
namespace TensorFrontier.Robust

variable {F K I H σ : Type} [Field F] [Field K] {t s d : ℕ}
  {o : I → H} {U V S T : Finset H} {p q : MvPolynomial σ K}

def weight (v : H → ℝ) (S : Finset H) := ∑ i ∈ S, v i

def Split [DecidableEq H] (v : H → ℝ) :=
  { p : Finset H × Finset H // Disjoint p.1 p.2 ∧
    weight v p.1 ≤ 1/2 ∧ weight v p.2 ≤ 1/2 ∧ 1/2 < weight v (p.1 ∪ p.2) }

instance {v : H → ℝ} [Fintype H] [DecidableEq H] : Fintype (Split v) := by unfold Split; infer_instance

namespace Split
variable [DecidableEq H] {v : H → ℝ}

abbrev left (j : Split v) := j.val.1
abbrev right (j : Split v) := j.val.2
def both (j : Split v) := j.left ∪ j.right

end Split

variable [Fintype H] [DecidableEq H] {v : H → ℝ} {f g : Values K I t}
  {P : Split v → Fin s → Values K I t}

def Generated (o : I → H) (P : Split v → Fin s → Values K I t)
    (S : Finset H) (f : Values K I t) :=
  ∃ W : Split v → Fin s → Values K I t,
    (∀ j a, Sees o (S \ j.both) (W j a) ∧ (¬j.both ⊆ S → W j a = 0)) ∧
    f = ∑ j, ∑ a, P j a * W j a

namespace Generated

theorem zero : Generated o P S 0 := by
  refine ⟨fun _ _ => 0,fun _ _ => ⟨Sees.const 0,fun _ => rfl⟩,?_⟩
  simp

theorem add (a : Generated o P S f) (b : Generated o P S g) : Generated o P S (f+g) := by
  obtain ⟨X,hX,rfl⟩ := a
  obtain ⟨Y,hY,rfl⟩ := b
  refine ⟨fun j i => X j i + Y j i,fun j i => ⟨(hX j i).1.plus (hY j i).1,
    fun e => by simp only [(hX j i).2 e,(hY j i).2 e,add_zero]⟩,?_⟩
  simp only [mul_add,sum_add_distrib]

theorem sub (a : Generated o P S f) (b : Generated o P S g) : Generated o P S (f-g) := by
  obtain ⟨X,hX,rfl⟩ := a
  obtain ⟨Y,hY,rfl⟩ := b
  refine ⟨fun j i => X j i - Y j i,fun j i => ⟨(hX j i).1.minus (hY j i).1,
    fun e => by simp only [(hX j i).2 e,(hY j i).2 e,sub_zero]⟩,?_⟩
  simp only [mul_sub,sum_sub_distrib]

theorem sum {J : Type} (L : Finset J) {x : J → Values K I t}
    (h : ∀ j ∈ L, Generated o P S (x j)) : Generated o P S (∑ j ∈ L, x j) := by
  induction L using Finset.induction_on with
  | empty => rw [sum_empty];exact zero
  | @insert i L no ih =>
    rw [sum_insert no]
    exact (h i (mem_insert_self ..)).add (ih (fun _ he => h _ (mem_insert_of_mem he)))

theorem one (j : Split v) (a : Fin s) (le : j.both ⊆ S) : Generated o P S (P j a) := by
  refine ⟨fun p i => if p = j then if i = a then 1 else 0 else 0,?_,?_⟩
  · intro p i
    dsimp only
    by_cases h : p = j
    · subst p
      rw [ite_eq_left rfl]
      refine ⟨?_,fun e => (e le).elim⟩
      split
      · exact Sees.const 1
      · exact Sees.const 0
    rw [ite_eq_right h]
    exact ⟨Sees.const 0,fun _ => rfl⟩
  · simp [mul_ite]

theorem mul (a : Generated o P U f) (sub : U ⊆ S) (b : Sees o (S \ U) g) :
    Generated o P S (f*g) := by
  obtain ⟨X,hX,rfl⟩ := a
  refine ⟨fun j i => X j i * g,fun j i => ?_,by simp only [sum_mul,mul_assoc]⟩
  by_cases yes : j.both ⊆ U
  · refine ⟨((hX j i).1.mono ?_).times (b.mono ?_),fun h => (h (yes.trans sub)).elim⟩
    · exact sdiff_subset_sdiff sub Subset.rfl
    · exact sdiff_subset_sdiff Subset.rfl yes
  simp only [(hX j i).2 yes,zero_mul]
  exact ⟨Sees.const 0,fun _ => trivial⟩

end Generated

end TensorFrontier.Robust
