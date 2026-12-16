import TensorFrontier.AngularDistance

/-!
# Approaching a vertex in the angular graph

Distances below π to an original vertex have a minimizing endpoint.
They obey the triangle inequality through every original vertex.
-/
noncomputable section
open Set Real
open scoped Classical
namespace TensorFrontier.Angles

variable {V : Type*} {G : SimpleGraph V} {x y z : Direction G}
  {u v i j : V} {s t r : ℝ}

def On (x : Direction G) (h : G.Adj u v) := ∃ t, ∃ ht : t ∈ Icc 0 len, x = piece h t ht

theorem On.flip {h : G.Adj u v} (a : On x h) : On x h.symm := by
  obtain ⟨t,ht,rfl⟩ := a
  exact ⟨_,_,piece_flip h t ht⟩

theorem On.left (h : G.Adj u v) : On (node G u) h :=
  ⟨0,⟨le_rfl,len_pos.le⟩,(piece_start _ _).symm⟩

theorem On.right (h : G.Adj u v) : On (node G v) h :=
  ⟨len,⟨len_pos.le,le_rfl⟩,(piece_end _ _).symm⟩

theorem On.transfer {h : G.Adj u v} {e : G.Adj i j} {ht : t ∈ Icc 0 len}
    (hp : t ∈ Ioo 0 len) (a : On (piece h t ht) e) (b : On x e) : On x h := by
  obtain ⟨s,hs,q⟩ := a
  have p := hit_piece h (ht := ht) hp.2
  have r := Hit.exists_other h (ht := ht) hp.1
  rw [q] at p r
  rcases p.from_piece with ⟨rfl,_⟩|⟨rfl,_⟩ <;>
    rcases r.from_piece with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact (h.ne rfl).elim
  · exact b
  · exact b.flip
  · exact (h.ne rfl).elim

variable [Finite V]

theorem δ_left (h : G.Adj u v) (ht : t ∈ Icc 0 len) :
    δ (node G u) (piece h t ht) = t := by
  have p := δ_piece h (show (0:ℝ) ∈ Icc 0 len from ⟨le_rfl,len_pos.le⟩) ht
  rwa [piece_start, zero_sub,abs_neg,abs_of_nonneg ht.1] at p

theorem δ_right (h : G.Adj u v) (ht : t ∈ Icc 0 len) :
    δ (node G v) (piece h t ht) = len-t := by
  rw [piece_flip, δ_left]

theorem Hit.distance (p : Hit x i t) : δ x (node G i) = t := by
  rcases p.decompose with ⟨rfl,rfl⟩|⟨j,h,a,rfl⟩
  · exact (δ_sep _ _).mpr rfl
  · exact (δ_comm _ _).trans (δ_left h ⟨a.1.le,a.2.le⟩)

theorem Hit.via (p : Hit x i s) (j : V) : δ x (node G j) ≤ s + turn G i j := by
  simpa only [add_zero] using (Cost.cross p (hit_node G j)).bound

omit [Finite V] in
private theorem reach_piece (h : G.Adj u v) (ht : t ∈ Icc 0 len) :
    ∃ i s, Hit (piece h t ht) i s ∧ t = s + turn G i u := by
  rcases ht.2.eq_or_lt with rfl|hp
  · rw [piece_end]
    exact ⟨v,0,hit_node G v,by rw [turn_edge h.symm,zero_add]⟩
  exact ⟨u,t,hit_piece h hp,by rw [turn_self,add_zero]⟩

omit [Finite V] in
private theorem reach_direct {e : G.Adj i j} {hs : s ∈ Icc 0 len} {ht : t ∈ Icc 0 len}
    (q : node G u = piece e t ht) :
    ∃ k d, Hit (piece e s hs) k d ∧ |s-t| = d + turn G k u := by
  have a := hit_node G u
  rw [q] at a
  rcases a.from_piece with ⟨rfl,r⟩ | ⟨rfl,r⟩
  · rw [← r,sub_zero,abs_of_nonneg hs.1]
    exact reach_piece e hs
  · have p : t = len := by linarith
    rw [p,abs_of_nonpos (sub_nonpos.mpr hs.2),neg_sub,piece_flip]
    exact reach_piece e.symm _

theorem reach (p : δ x (node G u) < π) :
    ∃ i s, Hit x i s ∧ δ x (node G u) = s + turn G i u := by
  generalize hd : δ x (node G u) = d at *
  have b := best x (node G u)
  rw [hd] at b
  cases b with
  | cap => exact (lt_irrefl _ p).elim
  | cross h k =>
    obtain ⟨rfl,rfl⟩ := k.from_node
    exact ⟨_,_,h,add_zero _⟩
  | direct e hs ht a q =>
    subst x
    exact reach_direct q

theorem δ_nodes (G : SimpleGraph V) (i j : V) : δ (node G i) (node G j) = turn G i j := by
  apply le_antisymm
  · simpa using (hit_node G i).via j
  rcases (δ_le (node G i) (node G j)).eq_or_lt with h|h
  · rw [h]; exact (turn_range G i j).2
  obtain ⟨k,s,p,e⟩ := reach h
  obtain ⟨rfl,rfl⟩ := p.from_node
  rw [e,zero_add]

theorem entry (h : δ x (node G i) < len) : Hit x i (δ x (node G i)) := by
  obtain ⟨j,s,p,e⟩ := reach (h.trans len_lt)
  by_cases q : j = i
  · subst j
    rw [e,turn_self,add_zero]
    exact p
  linarith only [e,h,p.range.1,turn_lower G q]

theorem approach (x : Direction G) (i j : V) :
    δ x (node G j) ≤ δ x (node G i) + turn G i j := by
  rcases (δ_le x (node G i)).eq_or_lt with h|h
  · linarith only [h,(turn_range G i j).1,δ_le x (node G j)]
  obtain ⟨k,s,p,e⟩ := reach h
  linarith only [e,p.via j,turn_triangle G k i j]

theorem through (x y : Direction G) (i : V) :
    δ x y ≤ δ x (node G i) + δ y (node G i) := by
  rcases (δ_le x (node G i)).eq_or_lt with h|h
  · linarith only [h,δ_le x y,δ_nn y (node G i)]
  rcases (δ_le y (node G i)).eq_or_lt with k|k
  · linarith only [k,δ_le x y,δ_nn x (node G i)]
  obtain ⟨a,s,p,e⟩ := reach h
  obtain ⟨b,t,q,f⟩ := reach k
  linarith only [e,f,(Cost.cross p q).bound,turn_triangle G a i b,turn_comm G b i]

end TensorFrontier.Angles
