import Kirby333.Matching
import Kirby333.Product

/-! Splicing along discarded caps. The gluing input refers to the spaces and
the universal property of a quotient. It has no generating data or degree. -/
noncomputable section
namespace Kirby333

structure Body (k : ℕ) where
  M : Closed3
  X : TopCat.{0}
  incl : C(X,M.X)
  hole : Fin k → C(Sphere,X)

structure Piece (g k : ℕ) extends Body k where
  left : C(Handle g,X)
  right : C(Handle g,X)

variable {g k : ℕ}

/-- PL predicates. Good means a filled manifold with k parametrized
punctures. Standard means two parametrized caps and a punctured product.
The parameterizations of the holes have coherent boundary orientations. -/
structure Atlas extends Models where
  good : ∀ {k}, Body k → Prop
  sheet : ℕ → TopCat.{0}
  haus : ∀ g, T2Space (sheet g)
  middle : ∀ {g k}, Piece g k → Span (sheet g)
  framed : ∀ {g k}, Piece g k → Prop
  inside : ∀ g, Set (Handle g)

def Atlas.standard (D : Atlas) (A : Piece g k) : Prop :=
  D.framed A ∧ ProductRegion (D.middle A)

/-- Diagram for a cut and paste. U and V are the two retained sides,
E parametrizes the identified boundary, and the middle is I × E. -/
structure Seam (A : Piece g 1) (B : Piece g k) (φ : Handle g ≃ₜ Handle g)
    (C' : Piece g (k+1)) where
  U : TopCat.{0}
  V : TopCat.{0}
  E : TopCat.{0}
  wall : C(E,Handle g)
  i : C(U,A.X)
  i_inj : Function.Injective i
  j : C(V,B.X)
  u : C(U,C'.X)
  v : C(V,C'.X)
  band : C(unitInterval × E,C'.X)
  quotient : Cover (either u v) band
  ends : ∀ x z, either u v x = band z →
    match x with
    | .inl a => z.1 = 0 ∧ i a = A.right (wall z.2)
    | .inr b => z.1 = 1 ∧ j b = B.left (φ (wall z.2))
  left : ∀ t, ∃ x, i x = A.left t ∧ u x = C'.left t
  right : ∀ t, ∃ x, j x = B.right t ∧ v x = C'.right t
  head : ∀ t, ∃ x, i x = A.hole 0 t ∧ u x = C'.hole 0 t
  tail : ∀ r t, ∃ x, j x = B.hole r t ∧ v x = C'.hole r.succ t

namespace Seam
variable {A : Piece g 1} {B : Piece g k} {φ : Handle g ≃ₜ Handle g}
  {C' : Piece g (k+1)} (S : Seam A B φ C')

theorem cover (z : C'.X) : (∃ t, S.u t = z) ∨ (∃ t, S.v t = z) ∨ (∃ t, S.band t = z) := by
  rcases S.quotient.cases z with ⟨x|y,e⟩ | h
  · exact .inl ⟨x,e⟩
  · exact .inr (.inl ⟨y,e⟩)
  · exact .inr (.inr h)

theorem paste (Z : TopCat.{0}) (f : C(A.X,Z)) (b : C(B.X,Z))
    (c : C(unitInterval × S.E,Z))
    (h₀ : ∀ t, c (0,t) = f (A.right (S.wall t)))
    (h₁ : ∀ t, c (1,t) = b (B.left (φ (S.wall t)))) :
    ∃ F : C(C'.X,Z), (∀ x, F (S.u x) = f (S.i x)) ∧
      (∀ x, F (S.v x) = b (S.j x)) ∧ ∀ x, F (S.band x) = c x := by
  let a := either (f.comp S.i) (b.comp S.j)
  have agree : ∀ x z, either S.u S.v x = S.band z → a x = c z := by
    rintro (x|y) ⟨t,z⟩ e
    · obtain ⟨ht,hx⟩ := S.ends _ _ e
      change t = 0 at ht
      subst t
      exact (congrArg f hx).trans (h₀ z).symm
    · obtain ⟨ht,hy⟩ := S.ends _ _ e
      change t = 1 at ht
      subst t
      exact (congrArg b hy).trans (h₁ z).symm
  obtain ⟨F,e,d⟩ := S.quotient.paste a c agree
  exact ⟨F,fun x => DFunLike.congr_fun e (.inl x),fun y => DFunLike.congr_fun e (.inr y),
    DFunLike.congr_fun d⟩

end Seam

structure CollarFacts (D : Atlas) : Prop where
  body : ∀ {g k} (A : Piece g k), D.standard A → D.good A.toBody
  split : ∀ {g k} (A : Piece g k), D.standard A → Split A.M g
  capOpen : ∀ {g k} (A : Piece g k), D.standard A →
    ∀ W : Set (Handle g), IsOpen W → W ⊆ D.inside g → IsOpen ((A.incl.comp A.left) '' W)
  leftInj : ∀ {g k} (A : Piece g k), D.standard A → Function.Injective A.left
  rightDisjoint : ∀ {g k} (A : Piece g k), D.standard A →
    ∀ x y, A.right x ≠ A.left y
  splice : ∀ {g k} (A : Piece g 1) (B : Piece g k), D.standard A → D.standard B →
    ∀ φ, D.reverse g φ → ∃ C' : Piece g (k+1), D.framed C' ∧ Nonempty (Seam A B φ C') ∧
      ∃ bridge mid : Span (D.sheet g), ProductRegion bridge ∧
        Nonempty (Join (D.middle A) bridge mid) ∧ Nonempty (Join mid (D.middle B) (D.middle C'))

/-- The only fresh product input is the inserted cylinder itself. -/
theorem splice_product {D : Atlas} (T : CollarFacts D) (A : Piece g 1) (B : Piece g k)
    (a : D.standard A) (b : D.standard B) (φ) (rev : D.reverse g φ) :
    ∃ C' : Piece g (k+1), D.standard C' ∧ Nonempty (Seam A B φ C') := by
  let _ := D.haus g
  obtain ⟨C',raw,seam,bridge,mid,p,⟨l⟩,⟨r⟩⟩ := T.splice A B a b φ rev
  exact ⟨C',⟨raw,product_join r (product_join l a.2 p) b.2⟩,seam⟩

variable {D : Atlas} {N : Closed3} {p : N.X} {m h : ℕ} {s : Free m →* Pi N}

/-- The point is reserved in the left cap. Local injectivity suffices for
the unoriented local degree test. -/
def Spot (D : Atlas) (p : N.X) (a : C(Handle g,N.X)) : Prop :=
  ∃ (t : Handle g) (W : Set (Handle g)), t ∈ W ∧ IsOpen W ∧ W ⊆ D.inside g ∧
    a t = p ∧ (∀ y, a y = p → y = t) ∧ Set.InjOn a W

structure Ready (D : Atlas) (p : N.X) (s : Free m →* Pi N)
    (a : Fin k → C(Sphere,N.X)) (hit : Prop)
    (A : Piece (m+h) k) (f : C(A.X,N.X)) : Prop where
  ok : D.standard A
  left : Label D.toModels s (f.comp A.left)
  right : Label D.toModels s (f.comp A.right)
  trace : ∀ i, f.comp (A.hole i) = a i
  confined : ∀ x, f x = p → ∃ t, A.left t = x
  safe : ¬ hit → Avoids f p
  spot : hit → Spot D p (f.comp A.left)

def Built (D : Atlas) (p : N.X) (s : Free m →* Pi N) (h : ℕ)
    (a : Fin k → C(Sphere,N.X)) (hit : Prop) : Prop :=
  ∃ (A : Piece (m+h) k) (f : C(A.X,N.X)), Ready D p s a hit A f

theorem prepend (T : CollarFacts D) (J : HandleFacts D.toModels)
    (hs : Function.Surjective s) {a : Fin (k+1) → C(Sphere,N.X)} {hit : Prop}
    (head : Built D p s h (fun _ : Fin 1 => a 0) hit)
    (tail : Built D p s h (fun i : Fin k => a i.succ) False) : Built D p s h a hit := by
  obtain ⟨A,f,F⟩ := head
  obtain ⟨B,b,G⟩ := tail
  have hr : Avoids (f.comp A.right) p := by
    intro x e
    obtain ⟨t,ht⟩ := F.confined _ e
    exact T.rightDisjoint A F.ok x t ht.symm
  have hb : Avoids b p := G.safe id
  obtain ⟨φ,rev,H,miss⟩ := matching J hs hr (fun t => hb (B.left t)) F.right G.left
  obtain ⟨C',ok,⟨S⟩⟩ := splice_product T A B F.ok G.ok φ rev
  let c : C(unitInterval × S.E,N.X) :=
    ⟨fun z => H (z.1, S.wall z.2), by fun_prop⟩
  obtain ⟨w,hu,hv,hc⟩ := S.paste N.X f b c
    (fun t => H.apply_zero (S.wall t)) (fun t => H.apply_one (S.wall t))
  have wl : w.comp C'.left = f.comp A.left := by
    ext t
    obtain ⟨x,i,u⟩ := S.left t
    simp only [ContinuousMap.comp_apply, ← u, hu, i]
  have wr : w.comp C'.right = b.comp B.right := by
    ext t
    obtain ⟨x,j,v⟩ := S.right t
    simp only [ContinuousMap.comp_apply, ← v, hv, j]
  have only : ∀ z, w z = p → ∃ x, S.u x = z ∧ f (S.i x) = p := by
    intro z hwp
    rcases S.cover z with ⟨x,rfl⟩ | ⟨x,rfl⟩ | ⟨x,rfl⟩
    · exact ⟨x,rfl,(hu x).symm.trans hwp⟩
    · exact (hb _ ((hv x).symm.trans hwp)).elim
    · exact (miss _ ((hc x).symm.trans hwp)).elim
  refine ⟨C', w, ok, wl.symm ▸ F.left, wr.symm ▸ G.right, ?_, ?_, ?_, ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero =>
      ext t
      obtain ⟨x,i,u⟩ := S.head t
      change w (C'.hole 0 t) = _
      rw [← u, hu, i]
      exact DFunLike.congr_fun (F.trace 0) t
    | succ r =>
      ext t
      obtain ⟨x,j,v⟩ := S.tail r t
      change w (C'.hole r.succ t) = _
      rw [← v, hv, j]
      exact DFunLike.congr_fun (G.trace r) t
  · intro z e
    obtain ⟨x,rfl,hx⟩ := only z e
    obtain ⟨t,ht⟩ := F.confined _ hx
    obtain ⟨y,hy,uy⟩ := S.left t
    exact ⟨t, uy.symm.trans (congrArg S.u (S.i_inj (hy.trans ht)))⟩
  · intro hn z e
    obtain ⟨x,_,hx⟩ := only z e
    exact F.safe hn _ hx
  · rw [wl]
    exact F.spot

theorem assemble (T : CollarFacts D) (J : HandleFacts D.toModels)
    (hs : Function.Surjective s) {a : Fin k → C(Sphere,N.X)} {hit : Prop}
    (hk : 0 < k)
    (one : ∀ i, Built D p s h (fun _ : Fin 1 => a i) (hit ∧ i.val = 0)) :
    Built D p s h a hit := by
  induction k, hk using Nat.le_induction generalizing hit with
  | base =>
    have e : (fun _ : Fin 1 => a 0) = a := by ext i; rw [Subsingleton.elim i 0]
    simpa only [e, Fin.val_zero, and_true] using one 0
  | succ k hk ih =>
    apply prepend T J hs
    · simpa using one 0
    · apply ih
      intro i
      simpa using one i.succ

end Kirby333
