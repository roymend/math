import TensorFrontier.Depth
import TensorFrontier.Simple
import TensorFrontier.Subdivide
import TensorFrontier.Tiles

/-!
# The graph-minor inputs for extraction

The hypotheses below are the ordinary excluded-grid theorem and the
excluded-forest theorem specialized to complete binary trees. The
proofs are in ExcludedGrid.lean and Forest.lean. For treedepth the
corresponding result is proved directly here.
-/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom
open Pattern
variable {P : Pattern} {G : IncidenceGraph} {V : Type} {E : V → V → Prop}

open IncidenceGraph

def GridTheorem : Prop := ∀ n ≥ 1, ∃ k, ∀ P : Pattern,
  ¬P.Width .circuit k → Nonempty (Minor P (adjacent n))

def ForestTheorem : Prop := ∀ j ≥ 1, ∀ L ≥ 1, ∃ k, ∀ P : Pattern,
  ¬P.Width .abp k → Nonempty (Minor P (copies L (edgeRel (BinaryTree.graph j))))

def Exclusion : Model → Prop
  | .circuit => GridTheorem
  | .abp => ForestTheorem
  | .formula => True

theorem embedded (f : V → P.V) (inj : Function.Injective f)
    (h : ∀ x y, E x y → P.Adj (f x) (f y)) : Nonempty (Minor P E) := by
  refine ⟨⟨fun x => {f x}, fun _ => singleton_nonempty _, ?_, ?_, ?_⟩⟩
  · intro u x hx y hy
    rw [mem_singleton.mp hx,mem_singleton.mp hy]
    exact ⟨_,Way.stay (mem_singleton_self _)⟩
  · intro u v z hu hv
    exact inj ((mem_singleton.mp hu).symm.trans (mem_singleton.mp hv))
  · intro u v e
    exact ⟨_,mem_singleton_self _,_,mem_singleton_self _,h u v e⟩

theorem path_minor {L d : ℕ} (h : ¬P.Width .formula (L*d)) :
    Nonempty (Minor P (copies L (edgeRel (path d)))) := by
  obtain ⟨x,f,_,inj,_,adj⟩ := path_of_depth h
  let g (a : Fin L × Fin d) := f (finProdFinEquiv a).castSucc
  have inj' : Function.Injective g := fun _ _ he =>
    finProdFinEquiv.injective (Fin.castSucc_injective _ (inj he))
  apply embedded g inj'
  rintro ⟨i,u⟩ ⟨j,v⟩ h
  change i=j ∧ edgeRel (path d) u v at h
  obtain ⟨rfl,e,rfl,rfl⟩ := h
  have eq : (finProdFinEquiv (i,(path d).right e)).castSucc =
      (finProdFinEquiv (i,(path d).left e)).succ := by
    apply Fin.ext
    simp [path]; omega
  unfold g
  rw [eq]
  exact adj _

theorem fixed_minor {m : Model} (ex : Exclusion m) (family : State.Family m G)
    {L : ℕ} (pos : 0 < L) :
    ∃ k, ∀ P : Pattern, ¬P.Width m k → Nonempty (Minor P (copies L (edgeRel G))) := by
  cases family with
  | path d hd => exact ⟨L*d,fun _ h => path_minor h⟩
  | tree j hj => exact ex j hj L pos
  | grid n hn =>
    obtain ⟨k,hk⟩ := ex (L*(2*n)) (by change 0 < L*(2*n); positivity)
    refine ⟨k,fun P h => ?_⟩
    obtain ⟨M⟩ := hk P h
    exact ⟨(M.squares pos).tiles⟩

theorem short_of_width {m : Model} (ex : Exclusion m) (family : State.Family m G)
    (A : ℕ) (pos : 0 < A) : ∃ k, ∀ P : Pattern, ¬P.Width m k →
      ∃ B, Net.Eligible ⟨G,family.regular⟩ P B ∧ A * B ≤ min P.l P.r := by
  obtain ⟨k,hk⟩ := fixed_minor ex family (L := 3*A) (by omega)
  refine ⟨k,fun P h => ?_⟩
  obtain ⟨M⟩ := hk P h
  exact M.small family.regular (family_simple family) pos

end TensorFrontier.Hom
