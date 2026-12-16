import TensorFrontier.ShadowBounds
import OAI.Hierarchy.PathWitness

/-!
# A long selected path forces large treedepth

Consider the interval of hubs remaining in a part of a decomposition.
Boundary vertices have labels outside this interval. Splitting cannot
separate consecutive hubs and forgetting one vertex costs at most one
index. No metric or algebraic assumptions enter this argument.
-/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom

open Pattern
namespace Shadow

variable {d : ℕ} {P : Pattern} {k : ℕ}
  {U A B : Finset P.V} {x : P.V} {l t : ℕ} {H : Shadow (IncidenceGraph.path d) P}

/-- The half-open interval carries no label on the boundary. -/
def Clear (H : Shadow (IncidenceGraph.path d) P) (U : Finset P.V) (l t : ℕ) :=
  ∀ i : Fin d, l ≤ i.val → i.val < t →
    H.hub i ∈ U ∧ ∀ x ∈ boundary U, H.label x ≠ i

theorem Clear.descend (c : H.Clear U l t) (ht : t ≤ d) (hlt : l < t)
    (sub : boundary A ⊆ boundary U) (start : H.hub (⟨l,by omega⟩ : Fin d) ∈ A) :
    H.Clear A l t := by
  have step (j : ℕ) (hj : l ≤ j) (j' : j < t) :
      H.hub (⟨j,by omega⟩ : Fin d) ∈ A := by
    induction j, hj using Nat.le_induction with
    | base => exact start
    | succ j hj ih =>
      let e : Fin (d-1) := ⟨j,by omega⟩
      by_contra no
      obtain ⟨x,hx,ha|hb⟩ := H.cross A e
        (fun eq => no (eq.mp (ih (by omega))))
      · exact (c ⟨j,by omega⟩ hj (by exact Nat.lt_trans (Nat.lt_succ_self _) j')).2 x (sub hx) ha
      · exact (c ⟨j+1,by omega⟩ (hj.trans (Nat.le_succ _)) j').2 x (sub hx) hb
  exact fun i hi hi' => ⟨step _ hi hi',fun x hx => (c i hi hi').2 x (sub hx)⟩

theorem Clear.drop (c : H.Clear (insert x A) l t) {a b : ℕ} (lo : l ≤ a) (hi : b ≤ t)
    (miss : ∀ i : Fin d, a ≤ i.val → i.val < b → H.label x ≠ i) :
    H.Clear A a b := by
  intro i hl hr
  have old := c i (lo.trans hl) (hr.trans_le hi)
  have ne := miss i hl hr
  refine ⟨(mem_insert.mp old.1).resolve_left (fun e => ne ?_),?_⟩
  · exact (congrArg H.label e.symm).trans (H.recover i)
  intro y hy
  rcases mem_insert.mp (boundary_insert (x := x) hy) with rfl|hb
  · exact ne
  · exact old.2 y hb

theorem interval (plan : P.Plan .formula k U) (ht : t ≤ d)
    (c : H.Clear U l t) : t-l < 2^k := by
  induction plan generalizing l t with
  | empty =>
    have : t ≤ l := by
      by_contra! h
      exact notMem_empty _ (c ⟨l,by omega⟩ le_rfl h).1
    rw [Nat.sub_eq_zero_of_le this]
    positivity
  | @split A B k _ _ _ cut _ _ left right =>
    by_cases h : l < t
    · rcases mem_union.mp (c ⟨l,by omega⟩ le_rfl h).1 with ha|hb
      · exact left ht (c.descend ht h cut.boundary_sub ha)
      · exact right ht (c.descend ht h (sub_right cut) hb)
    rw [Nat.sub_eq_zero_of_le (le_of_not_gt h)]
    positivity
  | @remove x A k _ pos _ _ ih =>
    have hk := pos rfl
    let z : Fin d := H.label x
    have left := ih ((min_le_left t z.val).trans ht)
      (c.drop (a := l) le_rfl (min_le_left t z.val) (by
        intro i _ hi e
        have he : z = i := e
        subst i
        omega))
    have right := ih ht
      (c.drop (b := t) (le_max_left l (z.val+1)) le_rfl (by
        intro i hi _ e
        have he : z = i := e
        subst i
        omega))
    have pow : 2^k = 2^(k-1)*2 := by
      rw [← pow_succ,Nat.sub_add_cancel hk]
    simp only [ite_true] at left right
    omega

theorem path (H : Shadow (IncidenceGraph.path d) P) (hd : 2^k ≤ d) :
    ¬P.Width .formula k := by
  intro hw
  have c : H.Clear univ 0 d := by simp [Clear,boundary]
  have e := interval hw.plan le_rfl c
  omega


end Shadow
end TensorFrontier.Hom
