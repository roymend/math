import Kirby333.Assembly

/-! The pinch and fold. Geometry supplies the diagram of the ordinary split
connected sum, independently of any target space or generating tuple. -/
noncomputable section
namespace Kirby333
open FundamentalGroup

structure Arm where
  T : TopCat.{0}
  hole : C(Sphere,T)
  attach : T
  mark : T
  separate : attach ≠ mark

/-- A marked auxiliary splitting with the same boundary basepoint on both sides. -/
structure Auxiliary (m : ℕ) where
  Z : TopCat.{0}
  base : Handle m
  l : C(Handle m,Z)
  r : C(Handle m,Z)
  meet : l base = r base

structure Charts extends Atlas where
  auxiliary : ∀ {m}, Auxiliary m → Prop
  /-- A punctured genus h splitting with an attaching point on the splitting
  surface and a marked point inside the left cap. -/
  summand : ℕ → Arm → Prop

variable {m h : ℕ} {D : Charts} {A : Arm}

/-- A wedge has the usual mapping property and no additional points. -/
structure Wedge (A : Arm) (m : ℕ) where
  W : TopCat.{0}
  base : Handle m
  i : C(A.T,W)
  j : C(Handle m,W)
  meet : i A.attach = j base
  cover : ∀ x, (∃ t, i t = x) ∨ (∃ t, j t = x)
  paste : ∀ (Z : TopCat.{0}) (a : C(A.T,Z)) (b : C(Handle m,Z)),
    a A.attach = b base → ∃ w : C(W,Z), w.comp i = a ∧ w.comp j = b

/-- The standard free factor from the double, read at either shortened cap. -/
def Factor (D : Charts) (W : Wedge A m)
    (c : C(Handle (m+h),W.W)) (v : Free m ≃* FundamentalGroup _ W.base) : Prop :=
  ∃ (d : c (D.origin _) = W.j W.base)
    (e : Both m h ≃* FundamentalGroup _ (D.origin (m+h))),
    ((atPoint c d).comp e.toMonoidHom).comp (first m h) =
      (FundamentalGroup.map W.j W.base).comp v.toMonoidHom

/-- Diagram obtained by pinching the summing sphere and folding the double.
The last three fields refer only to protected charts and free factors. -/
structure Pinch (D : Charts) (A : Arm) (m h : ℕ) where
  B : Piece (m+h) 1
  standard : D.standard B
  W : Wedge A m
  c : C(B.X,W.W)
  hole : c.comp (B.hole 0) = W.i.comp A.hole
  v : Free m ≃* FundamentalGroup _ W.base
  L : Factor (h := h) D W (c.comp B.left) v
  R : Factor (h := h) D W (c.comp B.right) v
  protectedChart : ∃ (t : Handle (m+h)) (U : Set (Handle (m+h))), t ∈ U ∧
    IsOpen U ∧ U ⊆ D.inside _ ∧ c (B.left t) = W.i A.mark ∧
    (∀ x, c x = W.i A.mark → x = B.left t) ∧
    Set.InjOn (c.comp B.left) U ∧ ∀ x ∈ U, ∃ y, W.i y = c (B.left x)

def PinchFacts (D : Charts) : Prop :=
  ∀ {h A}, D.summand h A → ∀ m, Nonempty (Pinch D A m h)

variable {N : Closed3} {s : Free m →* Pi N}

theorem factor_label {W : Wedge A m} {c : C(Handle (m+h),W.W)}
    {v : Free m ≃* FundamentalGroup _ W.base} (F : Factor D W c v)
    (w : C(W.W,N.X)) (f : C(Handle m,N.X)) (r : w.comp W.j = f)
    {b : N.X} (d : f W.base = b) (u : Path b N.pt)
    (eq : (fundamentalGroupMulEquivOfPath u).toMonoidHom.comp (atPoint f d) =
      s.comp v.symm.toMonoidHom) : Label D.toModels s (w.comp c) := by
  obtain ⟨dc,e,he⟩ := F
  subst f
  have dw : w (W.j W.base) = b := d
  refine ⟨b, (congrArg w dc).trans dw, u, e, ?_⟩
  unfold based
  rw [pi_comp c w dc dw]
  rw [pi_comp W.j w (rfl : W.j W.base = W.j W.base) dw, at_refl] at eq
  apply MonoidHom.ext
  intro x
  have hx : atPoint c dc (e (first m h x)) = FundamentalGroup.map W.j W.base (v x) :=
    DFunLike.congr_fun he x
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hx]
  simpa using DFunLike.congr_fun eq (v x)

theorem block (T : CollarFacts D.toAtlas) (J : HandleFacts D.toModels) (P : PinchFacts D)
    (good : D.summand h A) (p : N.X) (a : C(A.T,N.X))
    (inj : Function.Injective a) (hit : Prop)
    (atMark : hit → a A.mark = p) (off : ¬hit → Avoids a p) :
    Built D.toAtlas p s h (fun _ : Fin 1 => a.comp A.hole) hit := by
  obtain ⟨K⟩ := P good m
  have nb : a A.attach ≠ p := by
    by_cases e : hit
    · exact fun d => A.separate (inj (d.trans (atMark e).symm))
    · exact off e _
  let u := PathConnectedSpace.somePath (a A.attach) N.pt
  obtain ⟨f,d,hf,eq⟩ := J.graph N p (a A.attach) nb m K.W.base
    (s.comp K.v.symm.toMonoidHom) u
  obtain ⟨w,l,r⟩ := K.W.paste N.X a f d.symm
  have wi (t) : w (K.W.i t) = a t := DFunLike.congr_fun l t
  have wj (t) : w (K.W.j t) = f t := DFunLike.congr_fun r t
  have only (x) (e : w x = p) : hit ∧ x = K.W.i A.mark := by
    rcases K.W.cover x with ⟨t,rfl⟩ | ⟨t,rfl⟩
    · rw [wi] at e
      have hh : hit := Classical.byContradiction fun n => off n t e
      exact ⟨hh, congrArg K.W.i (inj (e.trans (atMark hh).symm))⟩
    · exact (hf t ((wj t).symm.trans e)).elim
  obtain ⟨t,U,ht,op,sub,mark,unique,localInj,inI⟩ := K.protectedChart
  refine ⟨K.B, w.comp K.c, K.standard, factor_label K.L w f r d u eq,
    factor_label K.R w f r d u eq, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [Subsingleton.elim i 0]
    ext x
    have hx : K.c (K.B.hole 0 x) = K.W.i (A.hole x) := DFunLike.congr_fun K.hole x
    simp only [ContinuousMap.comp_apply, hx, wi]
  · intro x e
    exact ⟨t,(unique x (only _ e).2).symm⟩
  · exact fun n x e => n (only (K.c x) e).1
  · intro hh
    refine ⟨t,U,ht,op,sub,?_,?_,?_⟩
    · simp only [ContinuousMap.comp_apply,mark,wi,atMark hh]
    · intro y e
      exact (T.leftInj K.B K.standard) (unique _ (only _ e).2)
    · intro x hx y hy e
      obtain ⟨z,hz⟩ := inI x hx
      obtain ⟨z',hz'⟩ := inI y hy
      simp only [ContinuousMap.comp_apply, ← hz, ← hz', wi] at e
      exact localInj hx hy (hz.symm.trans ((congrArg K.W.i (inj e)).trans hz'))

end Kirby333
