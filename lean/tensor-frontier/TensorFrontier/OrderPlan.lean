import TensorFrontier.Ancestors

/-!
# Obtaining an evaluation order from a tree or path decomposition

Pick a vertex with topmost occurrence of minimum level. The cone below
that bag splits off from the other vertices. If the cone contains all
remaining vertices, the same bag contains the entire outside boundary.
-/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom
namespace Pattern
variable {P : Pattern}

variable {A B U W : Finset P.V} {k : ℕ} {x y v : P.V} {m : Model}

variable {D : P.Bags} {a b c : D.Bag}

def Earlier (D : P.Bags) (U : Finset P.V) :=
  ∀ v ∈ boundary U, ∀ y ∈ U, D.level (apex D v) ≤ D.level (apex D y)

theorem Earlier.left (h : Earlier D (A ∪ B)) (ab : Apart A B) : Earlier D A :=
  fun _ hv _ hy => h _ (ab.boundary_sub hv) _ (mem_union_left _ hy)

theorem Earlier.right (h : Earlier D (A ∪ B)) (ab : Apart A B) : Earlier D B :=
  Earlier.left (by rwa [union_comm]) ab.symm

theorem Earlier.erase (h : Earlier D U) (hx : x ∈ U)
    (first : ∀ y ∈ U, D.level (apex D x) ≤ D.level (apex D y)) :
    Earlier D (U.erase x) := by
  intro v hv y hy
  have e := boundary_insert (x := x) hv
  rw [insert_erase hx] at e
  rcases mem_insert.mp e with rfl|l
  · exact first y (mem_of_mem_erase hy)
  · exact h _ l _ (mem_of_mem_erase hy)

theorem cone_bound (early : Earlier D U) (hx : x ∈ U)
    (all : ∀ y ∈ U, Above D (apex D x) (apex D y))
    (width : ∀ i, (D.bag i).card ≤ k+1) : (boundary U).card ≤ k := by
  have sub : insert x (boundary U) ⊆ D.bag (apex D x) := by
    intro z hz
    rcases mem_insert.mp hz with rfl|h
    · exact at_apex _ _
    obtain ⟨_,y,hy,adj⟩ := boundary_iff.mp h
    obtain ⟨a,l,r⟩ := shared_bag D adj
    have down := (all y hy).trans (above_of_mem r)
    have up := Above.sort ((above_of_mem l).compare down) (early _ h _ hx)
    exact between_mem l up down
  have h := (card_le_card sub).trans (width _)
  rw [card_insert_of_notMem (fun he => (boundary_iff.mp he).1 hx)] at h
  omega

theorem from_bags (D : P.Bags) (width : ∀ i, (D.bag i).card ≤ k+1)
    (model : m ≠ .formula) (linear : m = .abp → Linear D)
    (U : Finset P.V) (early : Earlier D U) : P.Plan m k U := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases ne : U.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp ne]
      exact .empty _
    obtain ⟨x,hx,first⟩ := U.exists_min_image (fun x => D.level (apex D x)) ne
    by_cases all : ∀ y ∈ U, Above D (apex D x) (apex D y)
    · have bd := cone_bound early hx all width
      have prev := ih (U.erase x) (erase_ssubset hx) (early.erase hx first)
      rw [← insert_erase hx]
      refine .remove (notMem_erase _ _) (fun h => (model h).elim) ?_ ?_
      · rw [insert_erase hx]
        exact fun _ => bd
      · rwa [ite_eq_right model]
    have model' : m ≠ .abp :=
      fun e => all fun v hv => Above.sort (linear e _ _) (first v hv)
    let A := U.filter fun v => Above D (apex D x) (apex D v)
    let B := U \ A
    have sub : A ⊆ U := filter_subset _ _
    have eq : A ∪ B = U := union_sdiff_of_subset sub
    have ha : A.Nonempty := ⟨x,mem_filter.mpr ⟨hx,Above.refl _⟩⟩
    have hb : B.Nonempty := by
      push Not at all
      obtain ⟨v,hv,nv⟩ := all
      exact ⟨v,mem_sdiff.mpr ⟨hv,fun e => nv (mem_filter.mp e).2⟩⟩
    have cut : Apart A B := by
      refine ⟨disjoint_sdiff_self_right,?_⟩
      intro v hv w hw adj
      obtain ⟨_,h⟩ := mem_filter.mp hv
      obtain ⟨l,r⟩ := mem_sdiff.mp hw
      apply r
      apply mem_filter.mpr
      refine ⟨l,?_⟩
      rcases adjacent_order D adj with e|e
      · exact h.trans e
      · exact Above.sort (h.compare e) (first w l)
    have ax : A ⊂ U := by
      obtain ⟨v,hv⟩ := hb
      exact ⟨sub,fun h => (mem_sdiff.mp hv).2 (h (mem_sdiff.mp hv).1)⟩
    have bx : B ⊂ U := by
      obtain ⟨v,hv⟩ := ha
      exact ⟨sdiff_subset,fun h => (mem_sdiff.mp (h (sub hv))).2 hv⟩
    have old : Earlier D (A ∪ B) := eq.symm ▸ early
    exact eq ▸ (Plan.split model' ha hb cut (ih A ax (old.left cut)) (ih B bx (old.right cut)))

theorem Width.plan (h : P.Width m k) : P.Plan m k univ := by
  cases m with
  | formula => exact h
  | abp =>
    obtain ⟨D,lin,width⟩ := h
    exact from_bags D width (by decide) (fun _ => lin) _ (by simp [Earlier,boundary])
  | circuit =>
    obtain ⟨D,width⟩ := h
    exact from_bags D width (by decide) (by simp) _ (by simp [Earlier,boundary])

end Pattern
end TensorFrontier.Hom
