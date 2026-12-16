import TensorFrontier.AngularGraph
import Mathlib.Data.Set.Finite.Lattice

/-!
# Distances in the link

Below the cap π a route can cross at most one complete edge.
The candidates are the cap, direct travel inside one edge, and travel
via two endpoints, possibly the same endpoint. A coordinate difference
bounds the cost from below and is exact on an edge.
-/
noncomputable section
open Set Real
open scoped Classical
namespace TensorFrontier.Angles

variable {V : Type*} {G : SimpleGraph V} {x y z : Direction G}
  {u v i j : V} {s t r : ℝ}

inductive Cost (x y : Direction G) : ℝ → Prop where
  | cap : Cost x y π
  | cross {i j : V} {s t : ℝ} : Hit x i s → Hit y j t → Cost x y (s + turn G i j + t)
  | direct {i j : V} (h : G.Adj i j) {s t : ℝ} (hs : s ∈ Icc 0 len) (ht : t ∈ Icc 0 len) :
      x = piece h s hs → y = piece h t ht → Cost x y |s-t|

theorem Cost.flip (h : Cost x y r) : Cost y x r := by
  cases h with
  | cap => exact .cap
  | cross a b =>
    rw [turn_comm]
    convert Cost.cross b a using 1
    ring
  | direct e hs ht a b =>
    rw [abs_sub_comm]; exact .direct e ht hs b a

theorem Cost.nn (h : Cost x y r) : 0 ≤ r := by
  cases h with
  | cap => exact pi_pos.le
  | cross a b => exact add_nonneg (add_nonneg a.range.1 (turn_range _ _ _).1) b.range.1
  | direct => exact abs_nonneg _

theorem Direction.weights (x : Direction G) (i : V) : x.w i ∈ Icc 0 len := by
  rcases x.cases with ⟨u,rfl⟩|⟨u,v,t,h,p,rfl⟩
  · simp only [node,point]
    split <;> simp [len_pos.le]
  simp only [piece,line]
  split_ifs with hi hj hj
  · exact (h.ne (hi.symm.trans hj)).elim
  all_goals constructor <;> linarith [p.1,p.2]

theorem Hit.other (h : Hit x i s) (e : i ≠ j) : x.w j ≤ s := by
  by_cases p : 0 < x.w j
  · have q : Hit x j (len-x.w j) := ⟨p,rfl⟩
    obtain ⟨_,_,_,a⟩ := h.pair q e
    linarith
  exact (le_of_not_gt p).trans h.range.1

theorem Cost.lower (h : Cost x y r) (k : V) : x.w k - y.w k ≤ r := by
  cases h with
  | cap => linarith only [(x.weights k).2,(y.weights k).1,len_lt]
  | @cross i j s t a b =>
    by_cases he : i = j
    · subst j
      rw [turn_self]
      by_cases hk : i = k
      · subst k; linarith only [a.2,b.2,a.range.1]
      linarith only [a.other hk,(y.weights k).1,b.range.1]
    linarith only [(x.weights k).2,(y.weights k).1,turn_lower G he,a.range.1,b.range.1]
  | @direct i j e s t hs ht a b =>
    subst x y
    simp only [piece,line]
    split_ifs <;> linarith [le_abs_self (s-t),neg_le_abs (s-t)]

variable [Finite V]

private theorem exists_min (x y : Direction G) : ∃ r, Cost x y r ∧ ∀ s, Cost x y s → r ≤ s := by
  let f (p : V × V) := (len-x.w p.1) + turn G p.1 p.2 + (len-y.w p.2)
  let g (i : V) := |x.w i - y.w i|
  have h : {r | Cost x y r}.Finite := by
    refine ((finite_singleton π).union ((finite_range f).union (finite_range g))).subset ?_
    intro r h
    change Cost _ _ _ at h
    cases h with
    | cap => exact Or.inl rfl
    | @cross i j s t a b =>
      exact Or.inr (Or.inl ⟨(i,j),by simp [f,a.2,b.2]⟩)
    | @direct i j e s t hs ht a b =>
      subst x y
      exact Or.inr (Or.inr ⟨j,by simp [g,piece,line,e.ne']⟩)
  have ne : h.toFinset.Nonempty := ⟨π,h.mem_toFinset.mpr Cost.cap⟩
  obtain ⟨r,hr,hq⟩ := Finset.exists_min_image h.toFinset id ne
  exact ⟨r,h.mem_toFinset.mp hr,fun _ q => hq _ (h.mem_toFinset.mpr q)⟩

def δ (x y : Direction G) : ℝ := (exists_min x y).choose
theorem best (x y : Direction G) : Cost x y (δ x y) := (exists_min x y).choose_spec.1
theorem Cost.bound (e : Cost x y r) : δ x y ≤ r := (exists_min x y).choose_spec.2 r e
theorem δ_le (x y : Direction G) : δ x y ≤ π := Cost.cap.bound
theorem δ_nn (x y : Direction G) : 0 ≤ δ x y := (best x y).nn
theorem δ_comm (x y : Direction G) : δ x y = δ y x :=
  le_antisymm (best y x).flip.bound (best x y).flip.bound

theorem δ_sep (x y : Direction G) : δ x y = 0 ↔ x = y := by
  constructor
  · intro h
    apply Direction.ext
    funext k
    linarith only [(best x y).lower k, (best x y).flip.lower k, h]
  · rintro rfl
    apply le_antisymm _ (δ_nn _ _)
    rcases x.cases with ⟨u,rfl⟩|⟨u,v,t,h,p,rfl⟩
    · simpa [turn_self] using (Cost.cross (hit_node G u) (hit_node G u)).bound
    · simpa using (Cost.direct h (s := t) (t := t) ⟨p.1.le,p.2.le⟩
        ⟨p.1.le,p.2.le⟩ rfl rfl).bound

theorem δ_piece (h : G.Adj i j) (hs : s ∈ Icc 0 len) (ht : t ∈ Icc 0 len) :
    δ (piece h s hs) (piece h t ht) = |s-t| := by
  refine le_antisymm (Cost.direct h hs ht rfl rfl).bound (abs_le.mpr ?_)
  have e := best (piece h s hs) (piece h t ht)
  have p := e.lower j
  have q := e.flip.lower j
  simp only [piece,line,h.ne',↓reduceIte,zero_add] at p q
  change t-s ≤ δ (piece h s hs) (piece h t ht) at q
  exact ⟨by linarith only [q],p⟩

end TensorFrontier.Angles
