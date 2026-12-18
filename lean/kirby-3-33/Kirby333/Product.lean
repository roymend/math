import Kirby333.Pasting

/-! Gluing product regions with completely arbitrary endpoint markings. -/
noncomputable section
namespace Kirby333

structure Span (F : TopCat.{0}) where
  X : TopCat.{0}
  compact : CompactSpace X
  left : C(F,X)
  right : C(F,X)

attribute [instance] Span.compact

variable {F : TopCat.{0}} {A B C' : Span F}

/-- The left end is normalized. The right end may have any marking. -/
def ProductRegion (M : Span F) : Prop :=
  ∃ (a : M.X ≃ₜ unitInterval × F) (r : F ≃ₜ F),
    (∀ x, a (M.left x) = (0,x)) ∧ (∀ x, a (M.right x) = (1,r x))

structure Join (A B C' : Span F) where
  i : C(A.X,C'.X)
  j : C(B.X,C'.X)
  φ : F ≃ₜ F
  cover : Cover i j
  left : ∀ x, C'.left x = i (A.left x)
  right : ∀ x, C'.right x = j (B.right x)
  meet : ∀ x, i (A.right x) = j (B.left (φ x))
  only : ∀ x y, i x = j y → ∃ z, x = A.right z ∧ y = B.left (φ z)

namespace Interval
abbrev I := ↥unitInterval

def lo : C(I,I) := ⟨fun t => ⟨t.val / 2, by
  constructor <;> linarith [t.property.1,t.property.2]⟩,by fun_prop⟩
def hi : C(I,I) := ⟨fun t => ⟨(1+t.val) / 2, by
  constructor <;> linarith [t.property.1,t.property.2]⟩,by fun_prop⟩

theorem start : lo 0 = 0 := Subtype.ext (show (0:ℝ)/2 = 0 by norm_num)
theorem stop : hi 1 = 1 := Subtype.ext (show (1+(1:ℝ))/2 = 1 by norm_num)
theorem mid : lo 1 = hi 0 := Subtype.ext (show (1:ℝ)/2 = (1+0)/2 by norm_num)

theorem inj_lo : Function.Injective lo := by
  intro t u e
  have h : t.val / 2 = u.val / 2 := congrArg Subtype.val e
  exact Subtype.ext (by linarith)

theorem inj_hi : Function.Injective hi := by
  intro t u e
  have h : (1+t.val) / 2 = (1+u.val) / 2 := congrArg Subtype.val e
  exact Subtype.ext (by linarith)

theorem seam {t u : I} (e : lo t = hi u) : t = 1 ∧ u = 0 := by
  have h : t.val / 2 = (1+u.val) / 2 := congrArg Subtype.val e
  exact ⟨Subtype.ext (show t.val = 1 by linarith [t.property.2,u.property.1]),
    Subtype.ext (show u.val = 0 by linarith [t.property.2,u.property.1])⟩

theorem cover (t : I) : (∃ u, lo u = t) ∨ ∃ u, hi u = t := by
  rcases le_total (2*t.val) 1 with h|h
  · exact .inl ⟨⟨2*t.val,by linarith [t.property.1],h⟩,
      Subtype.ext (show 2*t.val/2 = t.val by ring)⟩
  · exact .inr ⟨⟨2*t.val-1,by linarith,by linarith [t.property.2]⟩,
      Subtype.ext (show (1+(2*t.val-1))/2 = t.val by ring)⟩
end Interval

open Kirby333.Interval

theorem product_join [T2Space F] (J : Join A B C') (ha : ProductRegion A)
    (hb : ProductRegion B) : ProductRegion C' := by
  obtain ⟨a,r,al,ar⟩ := ha
  obtain ⟨b,s,bl,br⟩ := hb
  let d := J.φ.symm.trans r
  let p : C(A.X,unitInterval × F) := ⟨fun x => (lo (a x).1,(a x).2),by fun_prop⟩
  let q : C(B.X,unitInterval × F) := ⟨fun x => (hi (b x).1,d (b x).2),by fun_prop⟩
  have same (x y) (e : J.i x = J.j y) : p x = q y := by
    obtain ⟨z,rfl,rfl⟩ := J.only _ _ e
    change (lo (a _).1,(a _).2) = (hi (b _).1,d (b _).2)
    simp [ar,bl,d,mid]
  obtain ⟨w,hp,hq⟩ := J.cover.paste _ _ same
  have u (x) : w (J.i x) = (lo (a x).1,(a x).2) := DFunLike.congr_fun hp x
  have v (y) : w (J.j y) = (hi (b y).1,d (b y).2) := DFunLike.congr_fun hq y
  have cross (x y) (e : w (J.i x) = w (J.j y)) : J.i x = J.j y := by
    rw [u,v] at e
    obtain ⟨hx,hy⟩ := seam (congrArg Prod.fst e)
    have hxy : (a x).2 = d (b y).2 := congrArg Prod.snd e
    let z := J.φ.symm (b y).2
    have ex : x = A.right z := a.injective ((Prod.ext hx hxy).trans (ar z).symm)
    have ey : y = B.left (J.φ z) := by
      apply b.injective
      rw [bl]
      exact Prod.ext hy (J.φ.apply_symm_apply _).symm
    exact (congrArg J.i ex).trans ((J.meet z).trans (congrArg J.j ey.symm))
  have inj : Function.Injective w := by
    intro x y e
    rcases J.cover.cases x with ⟨x,rfl⟩|⟨x,rfl⟩ <;>
      rcases J.cover.cases y with ⟨y,rfl⟩|⟨y,rfl⟩
    · rw [u,u] at e
      have y₂ := congrArg Prod.snd e
      exact congrArg J.i (a.injective (Prod.ext (inj_lo (congrArg Prod.fst e)) y₂))
    · exact cross x y e
    · exact (cross y x e.symm).symm
    · rw [v,v] at e
      exact congrArg J.j (b.injective (Prod.ext (inj_hi (congrArg Prod.fst e))
        (d.injective (congrArg Prod.snd e))))
  have onto : Function.Surjective w := by
    rintro ⟨t,x⟩
    rcases Interval.cover t with ⟨y,rfl⟩|⟨y,rfl⟩
    · exact ⟨J.i (a.symm (y,x)),by simp [u]⟩
    · exact ⟨J.j (b.symm (y,d.symm x)),by simp [v]⟩
  let e := Equiv.ofBijective w ⟨inj,onto⟩
  let homeo := Continuous.homeoOfEquivCompactToT2 (f := e) w.continuous
  refine ⟨homeo,s.trans d,?_,?_⟩
  · intro x
    change w (C'.left x) = _
    rw [J.left,u,al]
    exact Prod.ext start rfl
  · intro x
    change w (C'.right x) = _
    rw [J.right,v,br]
    exact Prod.ext stop rfl

end Kirby333
