import Kirby333.Blocks
import Kirby333.Pasting

/-! Derivation of the pinch and fold from ordinary split connected-sum
charts. The starts of the two free bases are deduced separately. -/
noncomputable section
namespace Kirby333
open FundamentalGroup

variable {m h : ℕ} {D : Charts} {A : Arm}

/-- Construct the wedge as the quotient of a disjoint union. -/
theorem wedge_exists (A : Arm) (b : Handle m) :
    ∃ W : Wedge A m, W.base = b ∧ Function.Injective W.i ∧ ∀ t, W.j t ≠ W.i A.mark := by
  let rel := fun x y : A.T ⊕ Handle m => x = .inl A.attach ∧ y = .inr b
  let i : C(A.T,Quot rel) := ⟨fun x => Quot.mk rel (.inl x),continuous_quot_mk.comp continuous_inl⟩
  let j : C(Handle m,Quot rel) := ⟨fun x => Quot.mk rel (.inr x),continuous_quot_mk.comp continuous_inr⟩
  have paste (Z : TopCat.{0}) (a : C(A.T,Z)) (f : C(Handle m,Z)) (e : a A.attach = f b) :
      ∃ c : C(Quot rel,Z), c.comp i = a ∧ c.comp j = f := by
    have well : ∀ x y, rel x y → either a f x = either a f y := by
      rintro _ _ ⟨rfl,rfl⟩
      exact e
    exact ⟨⟨Quot.lift (either a f) well,continuous_quot_lift well (either a f).continuous⟩,
      ContinuousMap.ext fun _ => rfl,ContinuousMap.ext fun _ => rfl⟩
  obtain ⟨r,l,r'⟩ := paste A.T (ContinuousMap.id _) (ContinuousMap.const _ A.attach) rfl
  have cover (x : Quot rel) : (∃ t, i t = x) ∨ (∃ t, j t = x) := by
    obtain ⟨t|t,e⟩ := Quot.exists_rep x
    · exact .inl ⟨t,e⟩
    · exact .inr ⟨t,e⟩
  refine ⟨⟨TopCat.of (Quot rel),b,i,j,Quot.sound (r := rel) ⟨rfl,rfl⟩,cover,paste⟩, rfl,?_,?_⟩
  · have inv : Function.LeftInverse r i := fun x => DFunLike.congr_fun l x
    exact inv.injective
  · intro t e
    exact A.separate ((DFunLike.congr_fun r' t).symm.trans
      ((congrArg r e).trans (DFunLike.congr_fun l A.mark)))

/-- One of the two shaved auxiliary halves in the boundary connected sum.
The disk-collapse map induces an isomorphism. The inclusion is a free
factor, expressed by extension of every basis (van Kampen). -/
structure Shaved (D : Charts) (m h : ℕ) (b : Handle m) where
  X : TopCat.{0}
  x : X
  cut : C(X,Handle (m+h))
  disk : C(X,Handle m)
  co : cut x = D.origin _
  db : disk x = b
  iso : Function.Bijective (atPoint disk db)
  extendBasis : ∀ u : Free m ≃* FundamentalGroup _ x,
    ∃ e : Both m h ≃* FundamentalGroup _ (D.origin (m+h)),
      e.toMonoidHom.comp (first m h) = (atPoint cut co).comp u.toMonoidHom

/-- Read a commutative square on a shaved half in the fundamental group. -/
theorem read_factor (W : Wedge A m) (S : Shaved D m h W.base)
    (c : C(Handle (m+h),W.W)) (eq : c.comp S.cut = W.j.comp S.disk)
    (v : Free m ≃* FundamentalGroup _ W.base) : Factor D W c v := by
  have d : c (D.origin _) = W.j W.base :=
    (congrArg c S.co).symm.trans ((DFunLike.congr_fun eq S.x).trans (congrArg W.j S.db))
  let e := MulEquiv.ofBijective (atPoint S.disk S.db) S.iso
  let u := v.trans e.symm
  obtain ⟨a,ha⟩ := S.extendBasis u
  have comm : (atPoint c d).comp (atPoint S.cut S.co) =
      (FundamentalGroup.map W.j W.base).comp (atPoint S.disk S.db) := by
    rw [← pi_comp S.cut c S.co d, ← at_refl, ← pi_comp S.disk W.j S.db rfl]
    congr 1
  refine ⟨d,a,?_⟩
  rw [MonoidHom.comp_assoc,ha,← MonoidHom.comp_assoc,comm,MonoidHom.comp_assoc]
  have inv : (atPoint S.disk S.db).comp u.toMonoidHom = v.toMonoidHom :=
    MonoidHom.ext fun x => e.apply_symm_apply (v x)
  rw [inv]

/-- An ordinary split connected sum, before any target maps are chosen.
U and V are the two sides of the summing sphere. The maps back to the
two original summands crush that sphere. -/
structure SumChart (D : Charts) (A : Arm) (h : ℕ) (T : Auxiliary m) where
  B : Piece (m+h) 1
  ok : D.standard B
  U : TopCat.{0}
  V : TopCat.{0}
  i : C(U,B.X)
  j : C(V,B.X)
  cover : Cover i j
  a : C(U,A.T)
  b : C(V,T.Z)
  overlap : ∀ x y, i x = j y → a x = A.attach ∧ b y = T.l T.base
  hole : ∀ t, ∃ x, i x = B.hole 0 t ∧ a x = A.hole t
  diskL : Shaved D m h T.base
  diskR : Shaved D m h T.base
  left : ∀ t, ∃ y, j y = B.left (diskL.cut t) ∧ b y = T.l (diskL.disk t)
  right : ∀ t, ∃ y, j y = B.right (diskR.cut t) ∧ b y = T.r (diskR.disk t)
  /-- An untouched open set on the original side. -/
  chart : ∃ (t : Handle (m+h)) (O : Set (Handle (m+h))) (r : Handle (m+h) → U),
    t ∈ O ∧ IsOpen O ∧ O ⊆ D.inside _ ∧ (∀ x ∈ O, i (r x) = B.left x) ∧
    a (r t) = A.mark ∧ (∀ y, a y = A.mark → y = r t) ∧ Set.InjOn (a ∘ r) O

structure SumCharts (D : Charts) : Prop where
  doubles : ∀ m, ∃ T : Auxiliary m, D.auxiliary T ∧ Cover T.l T.r ∧
    (∀ x y, T.l x = T.r y → x = y)
  free : ∀ m (x : Handle m), Nonempty (Free m ≃* FundamentalGroup _ x)
  charts : ∀ {A h}, D.summand h A → ∀ {m} (T : Auxiliary m), D.auxiliary T →
    Nonempty (SumChart D A h T)

/-- Fold the double by pasting identity maps, descend across the
summing sphere and verify both free factors and the protected chart. -/
theorem pinching (J : SumCharts D) : PinchFacts D := by
  intro h A good m
  obtain ⟨T,aux,dbl,ident⟩ := J.doubles m
  obtain ⟨S⟩ := J.charts good T aux
  obtain ⟨v⟩ := J.free m T.base
  obtain ⟨fold,l,r⟩ := dbl.paste (ContinuousMap.id _) (ContinuousMap.id _) ident
  have fl (x) : fold (T.l x) = x := DFunLike.congr_fun l x
  have fr (x) : fold (T.r x) = x := DFunLike.congr_fun r x
  obtain ⟨⟨Q,b,i,j,meet,cov,paste⟩,eb,inj,sep⟩ := wedge_exists A T.base
  change b = T.base at eb
  subst b
  let W : Wedge A m := ⟨Q,T.base,i,j,meet,cov,paste⟩
  have agree (x y) (e : S.i x = S.j y) :
      (i.comp S.a) x = (j.comp (fold.comp S.b)) y := by
    obtain ⟨h₁,h₂⟩ := S.overlap x y e
    simp only [ContinuousMap.comp_apply,h₁,h₂,fl,meet]
  obtain ⟨c,ci,cj⟩ := S.cover.paste _ _ agree
  have ca (x) : c (S.i x) = i (S.a x) := DFunLike.congr_fun ci x
  have cb (y) : c (S.j y) = j (fold (S.b y)) := DFunLike.congr_fun cj y
  refine ⟨⟨S.B,S.ok,W,c,?_,v,read_factor W S.diskL _ ?_ v,read_factor W S.diskR _ ?_ v,?_⟩⟩
  · apply ContinuousMap.ext
    intro t
    obtain ⟨x,hx,ex⟩ := S.hole t
    change c (S.B.hole 0 t) = i (A.hole t)
    rw [← hx,ca,ex]
  · apply ContinuousMap.ext
    intro t
    obtain ⟨y,hy,ey⟩ := S.left t
    change c (S.B.left (S.diskL.cut t)) = j (S.diskL.disk t)
    rw [← hy,cb,ey,fl]
  · apply ContinuousMap.ext
    intro t
    obtain ⟨y,hy,ey⟩ := S.right t
    change c (S.B.right (S.diskR.cut t)) = j (S.diskR.disk t)
    rw [← hy,cb,ey,fr]
  · obtain ⟨t,O,ρ,ht,op,sub,chart,point,unique,localInj⟩ := S.chart
    have onO (x) (hx : x ∈ O) : c (S.B.left x) = i (S.a (ρ x)) := by
      rw [← chart x hx,ca]
    refine ⟨t,O,ht,op,sub,(onO t ht).trans (congrArg i point),?_,?_,?_⟩
    · intro x e
      rcases S.cover.cases x with ⟨y,rfl⟩ | ⟨y,rfl⟩
      · exact (congrArg S.i (unique y (inj ((ca y).symm.trans e)))).trans (chart t ht)
      · exact (sep _ ((cb y).symm.trans e)).elim
    · intro x hx y hy e
      exact localInj hx hy (inj ((onO x hx).symm.trans (e.trans (onO y hy))))
    · exact fun x hx => ⟨_,(onO x hx).symm⟩

end Kirby333
