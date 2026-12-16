import TensorFrontier.Sweep

/-! # Pushing a maximal sweep across one new vertex -/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom
open Pattern Route
namespace Sweep
variable {P : Pattern} {w k : ℕ} {x y z : P.V}
open Border
variable {a b c d : Border P}

/-- Separators in the intervening part of the graph give intermediate borders. -/
theorem between (l : a ≤ b) (q : Cut P.Adj (b.seen \ a.past) a.front b.front) :
    ∃ d, a ≤ d ∧ d ≤ b ∧ d.size = q.wall.card := by
  have left : q.left ⊆ b.past := by
    intro x h
    by_contra no
    exact q.dst (mem_sdiff.mpr ⟨(mem_sdiff.mp (q.ls h)).1,no⟩) h
  have sub : a.seen ⊆ b.seen \ q.right := by
    intro x hx
    refine mem_sdiff.mpr ⟨l.2 hx,fun hr => ?_⟩
    exact q.src (mem_sdiff.mpr ⟨hx,(mem_sdiff.mp (q.rs hr)).2⟩) hr
  have dl : q.left ⊆ b.seen \ q.right :=
    fun _ h => mem_sdiff.mpr ⟨b.sub (left h),q.apart h⟩
  let d : Border P := ⟨a.past ∪ q.left,b.seen \ q.right,union_subset (a.sub.trans sub) dl,by
    intro x h y e
    rcases mem_union.mp h with hx|hx
    · exact sub (a.safe hx e)
    · exact mem_sdiff.mpr ⟨b.safe (left hx) e,fun hy => q.no hx hy e⟩⟩
  have eq : d.front = q.wall := by
    ext x
    simp only [front,d,Cut.wall,mem_sdiff,mem_union]
    tauto
  exact ⟨d,⟨subset_union_left,sub⟩,⟨union_subset l.1 left,sdiff_subset⟩,congrArg card eq⟩

structure Maximal (w : ℕ) (a : Border P) : Prop where
  good : Good w a
  stop : ∀ ⦃d⦄, a ≤ d → Good w d → d.size ≤ a.size → a = d

theorem Good.maximal (g : Good w a) : ∃ b, a ≤ b ∧ b.size ≤ a.size ∧ Maximal w b := by
  let S := univ.filter (fun b => a ≤ b ∧ Good w b ∧ b.size ≤ a.size)
  obtain ⟨b,hb,h⟩ := S.exists_max_image Border.weight
    ⟨a,mem_filter.mpr ⟨mem_univ _,le_rfl,g,le_rfl⟩⟩
  obtain ⟨l,gb,s⟩ := (mem_filter.mp hb).2
  exact ⟨b,l,s,gb,fun d u gd r => eq_weight u
    (h d (mem_filter.mpr ⟨mem_univ _,l.trans u,gd,r.trans s⟩))⟩

def add (a : Border P) (v : P.V) : Border P :=
  ⟨a.past,insert v a.seen,a.sub.trans (subset_insert ..),
    fun _ h _ e => mem_insert_of_mem (a.safe h e)⟩

theorem add_le (a : Border P) (v : P.V) : a ≤ add a v := ⟨Subset.rfl,subset_insert ..⟩

theorem add_front (nv : z ∉ a.seen) : (add a z).front = insert z a.front := by
  have np : z ∉ a.past := fun h => nv (a.sub h)
  ext x
  simp only [front,add,mem_sdiff,mem_insert]
  by_cases eq : x = z
  · simp [eq,np]
  · tauto

theorem add_size (nv : z ∉ a.seen) : (add a z).size = a.size + 1 := by
  unfold size
  rw [add_front nv,card_insert_of_notMem (show z ∉ a.front from fun h => nv (mem_sdiff.mp h).1)]

namespace Maximal

theorem next (h : Maximal w a) (hx : x ∈ a.front) : ∃ y, y ∉ a.seen ∧ P.Adj x y := by
  by_contra! no
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hx
  let d : Border P := ⟨insert x a.past,a.seen,insert_subset h1 a.sub,by
    intro u hu v e
    rcases mem_insert.mp hu with rfl|j
    · exact Classical.byContradiction fun n => no _ n e
    · exact a.safe j e⟩
  have le : a ≤ d := ⟨subset_insert ..,Subset.rfl⟩
  have g : Good w d := .forget (x := x) h.good rfl rfl
  have s : d.size ≤ a.size := card_le_card (sdiff_subset_sdiff Subset.rfl le.1)
  have u : x ∈ d.past := mem_insert_self ..
  rw [← h.stop le g s] at u
  contradiction

theorem advance (h : Maximal w a) (nv : z ∉ a.seen) (small : a.size ≤ w) :
    ∃ b, add a z ≤ b ∧ Maximal w b ∧ b.size = (add a z).size ∧
      Linked P.Adj (b.seen \ a.past) (add a z).front b.front (add a z).size := by
  have g : Good w (add a z) :=
    .see h.good (add_le a z) rfl (by rw [add_size nv];omega)
  obtain ⟨b,lb,sz,m⟩ := g.maximal
  obtain ⟨c,lc,cb,gc,minc⟩ := m.good.project lb
  have cmin : (add a z).size ≤ c.size := by
    rw [add_size nv]
    by_contra! bad
    have u : z ∈ c.seen := lc.2 (mem_insert_self ..)
    rw [← h.stop ((add_le a z).trans lc) gc (by omega)] at u
    contradiction
  refine ⟨b,lb,m,le_antisymm sz (cmin.trans (minc b lb le_rfl)),menger (adjSym P) ?_⟩
  intro q
  obtain ⟨d,l,r,s⟩ := between lb q
  exact (cmin.trans (minc d l r)).trans s.le

end Maximal
end Sweep
end TensorFrontier.Hom
