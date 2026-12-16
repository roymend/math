import TensorFrontier.AngleWeights
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Max

/-!
# The angular graph

Subdivide each allowed pair of a simple graph by a real interval
of length 2π/3. Directions are barycentric coordinates of total
mass 2π/3, supported on a vertex or one allowed pair.
-/
noncomputable section
open Set Real
open scoped Classical
namespace TensorFrontier.Angles

def len := 2*π/3

theorem len_pos : 0 < len := by unfold len; linarith [pi_pos]
theorem len_lt : len < π := by unfold len; linarith [pi_pos]
theorem three_len : 3*len = 2*π := by unfold len; ring

variable {V : Type*} {G : SimpleGraph V}

def point (u : V) (i : V) := if i = u then len else 0

def line (u v : V) (t : ℝ) (i : V) :=
  (if i = u then len-t else 0) + (if i = v then t else 0)

theorem line_flip (u v : V) (t : ℝ) : line u v t = line v u (len-t) := by
  ext i
  simp [line,add_comm]

theorem line_start (u v : V) : line u v 0 = point u := by
  ext i
  simp [line,point]

theorem line_end (u v : V) : line u v len = point v := by
  rw [line_flip,sub_self,line_start]

@[ext] structure Direction (G : SimpleGraph V) where
  w : V → ℝ
  form : (∃ u, w = point u) ∨ (∃ u v t, G.Adj u v ∧ t ∈ Ioo 0 len ∧ w = line u v t)

def node (G : SimpleGraph V) (u : V) : Direction G := ⟨point u,Or.inl ⟨u,rfl⟩⟩

def piece {u v : V} (h : G.Adj u v) (t : ℝ) (ht : t ∈ Icc 0 len) : Direction G :=
  ⟨line u v t, by
    rcases ht.1.eq_or_lt with rfl|hp
    · exact Or.inl ⟨u,line_start _ _⟩
    rcases ht.2.eq_or_lt with rfl|hq
    · exact Or.inl ⟨v,line_end _ _⟩
    exact Or.inr ⟨u,v,t,h,⟨hp,hq⟩,rfl⟩⟩

variable {u v i j : V} {s t : ℝ} {x y z : Direction G}

theorem rev_mem (h : t ∈ Icc 0 len) : len-t ∈ Icc 0 len :=
  ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩

theorem piece_flip (h : G.Adj u v) (t : ℝ) (ht : t ∈ Icc 0 len) :
    piece h t ht = piece h.symm (len-t) (rev_mem ht) :=
  Direction.ext (line_flip _ _ _)

theorem piece_start (h : G.Adj u v) (ht : (0:ℝ) ∈ Icc 0 len) :
    piece h 0 ht = node G u := Direction.ext (line_start _ _)

theorem piece_end (h : G.Adj u v) (ht : len ∈ Icc 0 len) :
    piece h len ht = node G v := Direction.ext (line_end _ _)

def Hit (x : Direction G) (i : V) (s : ℝ) : Prop := 0 < x.w i ∧ s = len-x.w i

theorem hit_node (G : SimpleGraph V) (u : V) : Hit (node G u) u 0 := by
  simp [Hit,node,point,len_pos]

theorem Hit.from_node (h : Hit (node G u) i s) : i = u ∧ s = 0 := by
  by_cases e : i = u <;> simp_all [Hit,node,point]

theorem hit_piece (h : G.Adj u v) {ht : t ∈ Icc 0 len} (p : t < len) :
    Hit (piece h t ht) u t := by
  simp [Hit,piece,line,h.ne,sub_pos.mpr p]

theorem Hit.from_piece {h : G.Adj u v} {ht : t ∈ Icc 0 len}
    (a : Hit (piece h t ht) i s) :
    (i = u ∧ s = t) ∨ (i = v ∧ s = len-t) := by
  by_cases e : i = u
  · subst i; simp_all [Hit,piece,line,h.ne]
  by_cases f : i = v
  · subst i; simp_all [Hit,piece,line]
  simp [Hit,piece,line,e,f] at a

theorem Direction.cases (x : Direction G) :
    (∃ u, x = node G u) ∨ (∃ u v t, ∃ (e : G.Adj u v) (p : t ∈ Ioo 0 len),
      x = piece e t ⟨p.1.le,p.2.le⟩) := by
  rcases x.form with ⟨u,h⟩|⟨u,v,t,e,p,h⟩
  · exact Or.inl ⟨u,Direction.ext h⟩
  · exact Or.inr ⟨u,v,t,e,p,Direction.ext h⟩

theorem Hit.decompose (a : Hit x i s) : (x = node G i ∧ s = 0) ∨
    ∃ j, ∃ (h : G.Adj i j) (p : s ∈ Ioo 0 len), x = piece h s ⟨p.1.le,p.2.le⟩ := by
  rcases x.cases with ⟨u,rfl⟩|⟨u,v,t,e,p,rfl⟩
  · obtain ⟨rfl,rfl⟩ := a.from_node
    exact Or.inl ⟨rfl,rfl⟩
  rcases a.from_piece with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inr ⟨_,e,p,rfl⟩
  · exact Or.inr ⟨_,e.symm,⟨sub_pos.mpr p.2,sub_lt_self _ p.1⟩,piece_flip e t _⟩

theorem Hit.range (a : Hit x i s) : 0 ≤ s ∧ s < len := by
  rcases a.decompose with ⟨_,rfl⟩|⟨_,_,p,_⟩
  · exact ⟨le_rfl,len_pos⟩
  · exact ⟨p.1.le,p.2⟩

theorem Hit.unique (a : Hit x i s) (b : Hit x i t) : s = t := a.2.trans b.2.symm

theorem Hit.pair (a : Hit x i s) (b : Hit x j t) (e : i ≠ j) :
    ∃ (h : G.Adj i j) (p : s ∈ Ioo 0 len), x = piece h s ⟨p.1.le,p.2.le⟩ ∧ t = len-s := by
  rcases a.decompose with ⟨rfl,rfl⟩|⟨k,h,p,rfl⟩
  · exact (e b.from_node.1.symm).elim
  rcases b.from_piece with ⟨h',_⟩|⟨rfl,rfl⟩
  · exact (e h'.symm).elim
  · exact ⟨h,p,rfl,rfl⟩

theorem Hit.exists_other (h : G.Adj u v) {ht : t ∈ Icc 0 len} (hp : 0 < t) :
    Hit (piece h t ht) v (len-t) := by
  rw [piece_flip]; exact hit_piece _ (sub_lt_self _ hp)

theorem Hit.canonical (h : Hit x i s) (b : s = 0) : x = node G i := by
  rcases h.decompose with ⟨e,_⟩|⟨_,_,p,_⟩
  · exact e
  · exact (p.1.ne b.symm).elim

/-- Angular distance between original vertices, capped at π. -/
def turn (G : SimpleGraph V) (i j : V) : ℝ :=
  if i = j then 0 else if G.Adj i j then len else π

theorem turn_self (G : SimpleGraph V) (i : V) : turn G i i = 0 := by simp [turn]
theorem turn_edge (h : G.Adj i j) : turn G i j = len := by simp [turn,h,h.ne]
theorem turn_comm (G : SimpleGraph V) (i j : V) : turn G i j = turn G j i := by
  simp [turn,eq_comm,SimpleGraph.adj_comm]

theorem turn_range (G : SimpleGraph V) (i j : V) : turn G i j ∈ Icc 0 π := by
  unfold turn
  split_ifs <;> constructor <;> linarith [pi_pos,len_pos,len_lt]

theorem turn_lower (G : SimpleGraph V) (h : i ≠ j) : len ≤ turn G i j := by
  simp only [turn,h,↓reduceIte]
  split
  · exact le_rfl
  · exact len_lt.le

theorem turn_triangle (G : SimpleGraph V) (i j k : V) :
    turn G i k ≤ turn G i j + turn G j k := by
  by_cases a : i = j
  · simp [a,turn_self]
  by_cases b : j = k
  · simp [b,turn_self]
  linarith only [(turn_range G i k).2,turn_lower G a,turn_lower G b,three_len,pi_pos]

end TensorFrontier.Angles
