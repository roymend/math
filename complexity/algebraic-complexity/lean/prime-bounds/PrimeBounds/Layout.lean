import PrimeBounds.Page
/-! # Attaching one page per edge, keeping the original flat -/
noncomputable section
open OAI.MatrixMultiplication OAI.LinearAlgebra.SpectralBooks
open OAI.HyperbolicObstruction
open scoped Classical BigOperators Topology RealInnerProductSpace
namespace PrimeBounds
open SiteTensor
namespace Path
open Circuit.Solve
variable {k q : ℕ}
variable {K X Y : Type} [Field K] [MetricSpace X] [MetricSpace Y]
variable {P : SpectralPlacementPrices K X} {Q : SpectralPlacementPrices K Y}

structure Layout (k q : ℕ) (X : Type) [MetricSpace X] where
  old : Space k q → X
  iso : Isometry old
  page : ∀ j : Edge k, Page old j

theorem some_pages (fl : Flats K) (q : ℕ) (s : Finset (Edge k)) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : SpectralPlacementPrices K X)
      (f : Space k q → X), CATZero X ∧ Isometry f ∧ ∀ j ∈ s, Nonempty (Page f j) := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨P⟩ := fl.space (Space k q)
    exact ⟨_,_,P,id,innerProductSpace_catZero _,isometry_id,by simp⟩
  | insert j s _ ih =>
    obtain ⟨X,_,P,f,hX,hf,h⟩ := ih
    obtain ⟨Y,_,Q,hY,⟨d⟩⟩ := (chart_shift hf (wall j)).opening P hX
    refine ⟨Y,_,Q,_,hY,d.old.isometry.comp hf,?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|m
    · exact ⟨attachPage d hY hf⟩
    · obtain ⟨p⟩ := h i m
      exact ⟨p.map d.old.isometry⟩

theorem layout (fl : Flats K) (k q : ℕ) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : SpectralPlacementPrices K X),
      CATZero X ∧ Nonempty (Layout k q X) := by
  obtain ⟨X,met,P,f,hX,hf,h⟩ := some_pages fl q (Finset.univ : Finset (Edge k))
  exact ⟨X,met,P,hX,⟨⟨f,hf,fun j => Classical.choice (h j (Finset.mem_univ _))⟩⟩⟩

namespace Layout

variable (a : Layout k q X)

def center := a.old 0

def placed (j : Edge k) (i : Vertex k) := (a.page j).point (-reflected j (vertex q i))

def site : End k → X
  | (none,false) => a.old (-vertex q 0)
  | (none,true) => a.old (-vertex q (Fin.last k))
  | (some (.inl i),_) => a.old (vertex q i)
  | (some (.inr j),false) => a.placed j j.castSucc
  | (some (.inr j),true) => a.placed j j.succ

@[simp] theorem site_A (i : Vertex k) (b : Bool) : a.site (some (A i),b) = a.old (vertex q i) := rfl
@[simp] theorem site_left (j : Edge k) : a.site (some (B j),false) = a.placed j j.castSucc := rfl
@[simp] theorem site_right (j : Edge k) : a.site (some (B j),true) = a.placed j j.succ := rfl

theorem at_origin (v : Space k q) : dist (a.old v) a.center = ‖v‖ := by
  rw [center,a.iso.dist_eq,dist_zero_right]

theorem tip_placed (j : Edge k) (i : Vertex k) (h : |vertex q i (wall j)| = amp) :
    Tip (a.old ∘ left (Axes k)) (a.placed j i) 1 := by
  refine (a.page j).tip (by rw [norm_neg,reflected_norm (norm_vertex _) h]) ?_ ?_
  · intro z
    rw [inner_neg_right,reflected_spine j (fun _ => spine_vertex _ _) z,neg_zero]
  · simp [amp_pos.le]

theorem tips (e : End k) : Tip (a.old ∘ left (Axes k)) (a.site e) 1 := by
  have hp (i : Vertex k) := (unit_tip left_iso (left_zero ..) (norm_vertex (q:=q) i)
    (fun _ => spine_vertex _ _)).map a.iso
  have hn (i : Vertex k) := (unit_tip (left_iso (I:=Fin q) (J:=Axes k)) (left_zero ..)
    (by simp : ‖-vertex q i‖ = 1) (fun _ => by simp [inner_neg_right])).map a.iso
  rcases e with ⟨(_|i|j),b⟩
  · cases b <;> exact hn _
  · exact hp _
  · cases b <;> exact a.tip_placed _ _ (by simp [abs_of_pos amp_pos])

end Layout

end Path
end PrimeBounds
