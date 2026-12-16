import TensorFrontier.AngularCosine

/-!
# Comparison across a vertex of the link

At a junction and for a fixed observation point, at most one branch
can lead toward the observer at distance less than π. Every other
branch admits the opposite trigonometric support.
-/
noncomputable section
open Set Real
open scoped Classical
namespace TensorFrontier.Angles

variable {V : Type*} {G : SimpleGraph V} {x y z : Direction G}
  {u v i j : V} {s t r : ℝ}

variable [Finite V]

def Toward (x : Direction G) (u v : V) : Prop :=
  ∃ s, Hit x v s ∧
    (δ x (node G u) + s = len ∨
      (δ x (node G u) < π ∧ δ x (node G u) = len+s))

theorem Toward.unique (p : Toward x u v) (q : Toward x u i)
    (a : u ≠ v) (b : u ≠ i) : v = i := by
  obtain ⟨s,h,e⟩ := p
  obtain ⟨t,k,f⟩ := q
  by_contra hi
  by_cases r : δ x (node G u) < len
  · obtain ⟨h₁,p,w,_⟩ := (entry r).pair h a
    rw [w] at k
    rcases k.from_piece with ⟨c,_⟩|⟨c,_⟩
    · exact b c.symm
    · exact hi c.symm
  obtain ⟨_,_,_,c⟩ := h.pair k hi
  have sn := h.range.1
  have tn := k.range.1
  rcases e with e|⟨e,e'⟩ <;> rcases f with f|⟨f,f'⟩ <;>
    linarith [three_len,pi_pos]

theorem away (h : G.Adj u v) (p : ¬Toward x u v) (ht : t ∈ Icc 0 len) :
    facing x (piece h t ht) ≤ cos (δ x (node G u)+t) := by
  by_cases a : On x h
  · obtain ⟨s,hs,rfl⟩ := a
    rcases hs.1.eq_or_lt with rfl|h₀
    · rw [piece_start,facing,δ_left,(δ_sep _ _).mpr rfl,zero_add]
    exfalso
    apply p
    refine ⟨len-s,Hit.exists_other h h₀,Or.inl ?_⟩
    rw [δ_comm,δ_left];ring
  rcases detour h a with e|e|e
  · exact front_support h a (Or.inl e.le) ht
  · rcases (δ_le x (node G u)).eq_or_lt with r|r
    · have q := back_support x h ht
      simpa only [r,cos_sub,cos_add,sin_pi,zero_mul,add_zero,sub_zero] using q
    exfalso
    apply p
    exact ⟨_,entry (by linarith only [e,r,three_len,pi_pos] :
        δ x (node G v) < len),Or.inr ⟨r,by linarith only [e]⟩⟩
  · exact front_support h a (Or.inr e) ht

theorem turn_piece (h : G.Adj u v) (k : G.Adj u i) (e : v ≠ i)
    (hs : s ∈ Icc 0 len) (ht : t ∈ Icc 0 len) (z : Direction G) :
    Joint s t (facing z (piece h s hs)) (facing z (node G u)) (facing z (piece k t ht)) := by
  have p : s ∈ Icc 0 π := ⟨hs.1,hs.2.trans len_lt.le⟩
  have q : t ∈ Icc 0 π := ⟨ht.1,ht.2.trans len_lt.le⟩
  by_cases a : Toward z u v
  · have b : ¬Toward z u i := fun b => e (a.unique b h.ne k.ne)
    exact (Joint.support q p (away k b ht) (back_support z h hs)).flip
  exact Joint.support p q (away h a hs) (back_support z k ht)

theorem Hit.span (p : Hit x u s) : Span facing (node G u) x s := by
  rcases p.decompose with ⟨rfl,rfl⟩|⟨v,h,k,rfl⟩
  · intro t ht
    obtain rfl : t = 0 := le_antisymm ht.2 ht.1
    exact ⟨node G u,fun z => by simp [Joint]⟩
  exact span_from h _

private theorem diff (p : 0 < s) (q : 0 < t) : |s-t| < s+t := by
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem turn_shortest (a : Hit x u s) (b : Hit y u t)
    (h : δ x y = s + t) (z : Direction G) :
    Joint s t (facing z x) (facing z (node G u)) (facing z y) := by
  rcases a.decompose with ⟨rfl,rfl⟩|⟨v,e,p,rfl⟩
  · simp [Joint]
  rcases b.decompose with ⟨rfl,rfl⟩|⟨i,f,q,rfl⟩
  · simp [Joint]
  by_cases c : v = i
  · subst i
    have d := δ_piece e (show s ∈ Icc 0 len from ⟨p.1.le,p.2.le⟩)
      (show t ∈ Icc 0 len from ⟨q.1.le,q.2.le⟩)
    exact ((diff p.1 q.1).ne (d.symm.trans h)).elim
  exact turn_piece e f c _ _ z

theorem turn_endpoint (a : Hit x u s) (h : G.Adj u v)
    (q : δ x (node G v) = s+len) (z : Direction G) :
    Joint s len (facing z x) (facing z (node G u)) (facing z (node G v)) := by
  rcases a.decompose with ⟨rfl,rfl⟩|⟨i,e,p,rfl⟩
  · simp [Joint]
  by_cases c : i = v
  · subst i
    have d := (δ_comm _ _).trans (δ_right e (show s ∈ Icc 0 len from ⟨p.1.le,p.2.le⟩))
    have k := d.symm.trans q
    linarith only [k,p.1]
  have d := turn_piece e h c (show s ∈ Icc 0 len from ⟨p.1.le,p.2.le⟩)
    (show len ∈ Icc 0 len from ⟨len_pos.le,le_rfl⟩) z
  rw [piece_end] at d
  exact d

end TensorFrontier.Angles
