import TensorFrontier.Width

/-!
# The depth-first search bound without a graph-theory assumption

If every nonempty component admits a starting vertex from which no
simple path has k edges, a forest of height at most k suffices.
-/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom
namespace Pattern
variable {P : Pattern}

variable {A B U W : Finset P.V} {k : ℕ} {x y v : P.V} {m : Model}

def Long (U : Finset P.V) (x : P.V) (k : ℕ) : Prop :=
  ∃ f : Fin (k+1) → P.V, f 0 = x ∧ Function.Injective f ∧
    (∀ i, f i ∈ U) ∧ ∀ i : Fin k, P.Adj (f i.castSucc) (f i.succ)

theorem Long.zero (h : x ∈ U) : Long U x 0 :=
  ⟨fun _ => x,rfl,fun i j _ => Fin.ext (by omega),fun _ => h,fun i => i.elim0⟩

theorem Long.mono (h : Long A x k) (le : A ⊆ B) : Long B x k := by
  obtain ⟨f,a,b,c,d⟩ := h
  exact ⟨f,a,b,fun i => le (c i),d⟩

theorem Long.extend (h : Long (U.erase x) y k) (hx : x ∈ U)
    (e : P.Adj x y) : Long U x (k+1) := by
  obtain ⟨f,rfl,inj,mem,adj⟩ := h
  let g : Fin (k+2) → P.V := Fin.cons x f
  have z : g 0 = x := rfl
  have s (i : Fin (k+1)) : g i.succ = f i := Fin.cons_succ _ _ _
  refine ⟨g,z,?_,?_,?_⟩
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact fun _ => rfl
    · intro he
      rw [z,s] at he
      exact ((mem_erase.mp (mem _)).1 he.symm).elim
    · intro he
      rw [z,s] at he
      exact ((mem_erase.mp (mem _)).1 he).elim
    · simp only [s]
      exact fun he => congrArg Fin.succ (inj he)
  · intro i
    cases i using Fin.cases
    · exact hx
    · rw [s]
      exact mem_of_mem_erase (mem _)
  · intro i
    cases i using Fin.cases with
    | zero => simpa only [Fin.castSucc_zero,z,s] using e
    | succ i =>
      rw [← Fin.succ_castSucc,s,s]
      exact adj i

def Starts (U : Finset P.V) (k : ℕ) := ∀ A ⊆ U, A.Nonempty →
  Apart A (U \ A) → ∃ x ∈ A, ¬Long U x k

theorem Starts.restrict (h : Starts U k) (le : A ⊆ U) (cut : Apart A (U \ A)) :
    Starts A k := by
  intro B lb nb ab
  have bc : Apart B (U \ B) := by
    refine ⟨disjoint_sdiff_self_right,?_⟩
    intro x hx y hy adj
    by_cases e : y ∈ A
    · exact ab.2 _ hx _ (mem_sdiff.mpr ⟨e,(mem_sdiff.mp hy).2⟩) adj
    · exact cut.2 _ (lb hx) _ (mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,e⟩) adj
  obtain ⟨x,hx,no⟩ := h B (lb.trans le) nb bc
  exact ⟨x,hx,fun a => no (a.mono le)⟩

theorem Starts.plan (h : Starts U k) : P.Plan .formula k U := by
  induction U using Finset.strongInductionOn generalizing k with
  | _ U ih =>
    by_cases ne : U.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp ne]
      exact .empty _
    by_cases split : ∃ A ⊂ U, A.Nonempty ∧ Apart A (U \ A)
    · obtain ⟨A,ax,na,cut⟩ := split
      have nb := sdiff_nonempty.mpr ax.2
      have bx : U \ A ⊂ U := by
        obtain ⟨x,hx⟩ := na
        exact ⟨sdiff_subset,fun u => (mem_sdiff.mp (u (ax.1 hx))).2 hx⟩
      have cut' : Apart (U \ A) (U \ (U \ A)) := by
        rw [sdiff_sdiff_self_left,inter_eq_right.mpr ax.1]
        exact cut.symm
      have l := ih A ax (h.restrict ax.1 cut)
      have r := ih _ bx (h.restrict bx.1 cut')
      exact (union_sdiff_of_subset ax.1) ▸ Plan.split (by decide) na nb cut l r
    have full : Apart U (U \ U) := by simp [Apart]
    obtain ⟨x,hx,no⟩ := h _ Subset.rfl ne full
    cases k with
    | zero => exact (no (Long.zero hx)).elim
    | succ k =>
      have smaller : Starts (U.erase x) k := by
        intro A le na cut
        have ax : A ⊂ U := Finset.ssubset_of_subset_of_ssubset le (erase_ssubset hx)
        by_contra! fail
        apply split
        refine ⟨A,ax,na,disjoint_sdiff_self_right,?_⟩
        intro y hy v hv adj
        by_cases ev : v=x
        · subst v
          exact no ((fail y hy).extend hx adj.symm)
        · obtain ⟨inU,notA⟩ := mem_sdiff.mp hv
          exact cut.2 _ hy _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨ev,inU⟩,notA⟩) adj
      have prev := ih _ (erase_ssubset hx) smaller
      rw [← insert_erase hx]
      exact .remove (notMem_erase _ _) (by simp) (by simp) (by simpa using prev)

theorem path_of_depth (h : ¬P.Width .formula k) : ∃ x, Long (P := P) univ x k := by
  by_contra! no
  apply h
  apply Starts.plan
  intro A _ na _
  obtain ⟨x,hx⟩ := na
  exact ⟨x,hx,no x⟩

end Pattern
end TensorFrontier.Hom
