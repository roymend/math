import Kirby333.Tube

noncomputable section
namespace Kirby333

variable {D : Geometry} {N : Closed3} {p : N.X} {k : ℕ}

/-- The two boundary calculations and the extension across the *one*
new sphere. The core may be oriented oppositely to the target. -/
theorem cancel (J : HomologyFacts D) (W : Window N p)
    (P : Region k) (a : C(P.X,↥W.U)) (pa : D.oriented P)
    (R : Region (k+1)) (b : C(R.X,↥W.U)) (rb : D.oriented R)
    (same : ∀ i, b.comp (R.face i.succ) = a.comp (P.face i)) :
    ∃ e : C(Ball,↥W.U), e.comp rim = b.comp (R.face 0) := by
  obtain ⟨o⟩ := J.sphere
  have inner := J.boundary P pa _ a o
  have all := J.boundary R rb _ b o
  rw [Fin.sum_univ_succ] at all
  simp only [same,inner,add_zero] at all
  obtain ⟨z,hz⟩ := J.hurewicz _ W.simple _ o all
  exact cone _ z hz

variable {B : Body (k+1)} {q : B.X}

/-- Replace the map on the shell. There is no requirement to extend
the original map on any of the old holes separately. -/
theorem fill (J : HomologyFacts D) (T : TubeFacts D)
    (good : D.good B) (W : Window N p)
    (P : Region (k+1)) (a : C(P.X,↥W.U)) (pa : D.oriented P)
    (E : Ends B q) (γ : Routes E) (neat : D.neat E γ)
    (g : C(B.X,N.X)) (gq : g q = p) (u : ∀ x, g x = p → x = q)
    (arcs : ∀ i t, g (γ i t).val ∈ W.U)
    (faces : ∀ i, g.comp (B.hole i) = W.inc.comp (a.comp (P.face i))) :
    ∃ w : C(B.M.X,N.X), (∀ y, w y = p → y = B.incl q) ∧
      ∃ V : Set B.X, IsOpen V ∧ q ∈ V ∧ ∀ x ∈ V, w (B.incl x) = g x := by
  let O := g ⁻¹' W.U
  have qo : q ∉ O := fun h =>
    W.miss (Eq.subst (motive := fun x => x ∈ W.U) gq h)
  have bd : ∀ i t, B.hole i t ∈ O := by
    intro i t
    change (g.comp (B.hole i)) t ∈ W.U
    rw [faces]
    exact (a (P.face i t)).property
  obtain ⟨S⟩ := T good E γ neat O (W.op.preimage g.continuous) qo bd arcs
  let b : C(S.shell.X,↥W.U) :=
    ⟨fun x => ⟨g (S.r x), S.thin x⟩, (g.continuous.comp S.r.continuous).subtype_mk _⟩
  have same (i) : b.comp (S.shell.face i.succ) = a.comp (P.face i) := by
    apply ContinuousMap.ext
    intro t
    apply Subtype.ext
    change g ((S.r.comp (S.shell.face i.succ)) t) = _
    rw [S.inner]
    exact DFunLike.congr_fun (faces i) t
  obtain ⟨e,he⟩ := cancel J W P a pa S.shell b S.oriented same
  have eq : (W.inc.comp e).comp rim = (g.comp S.r).comp (S.shell.face 0) := by
    change W.inc.comp (e.comp rim) = _
    rw [he]
    rfl
  obtain ⟨w,out,inside⟩ := S.paste N.X g (W.inc.comp e) eq
  refine ⟨w,?_,interior S.exterior,isOpen_interior,S.near,fun x hx => out x (interior_subset hx)⟩
  intro y h
  rcases S.cover y with ⟨x,hx,rfl⟩ | ⟨x,rfl⟩
  · exact congrArg B.incl (u _ ((out x hx).symm.trans h))
  · have hp : (e x).val = p := (DFunLike.congr_fun inside x).symm.trans h
    exact (W.miss (Eq.subst (motive := fun t => t ∈ W.U) hp (e x).property)).elim

/-- Local degree at a point with one inverse image, using invariance of
domain and the choice of source orientation. -/
def LocalDegree : Prop :=
  ∀ (M N : Closed3) (w : C(M.X,N.X)) (z : M.X) (V : Set M.X),
    z ∈ V → IsOpen V → Set.InjOn w V → (∀ y, w y = w z → y = z) →
    ∃ (a : Orientation M.X) (b : Orientation N.X), push 3 w (a 1) = b 1

structure FillingFacts (D : Geometry) : Prop where
  puncture : PunctureFact
  arcs : ArcFacts D.toPL
  tubes : TubeFacts D
  homology : HomologyFacts D
  localDegree : LocalDegree

variable {m h : ℕ} {s : Free m →* Pi N}

/-- Close a chain and retain the same Heegaard bound. -/
theorem close_chain (C₀ : CollarFacts D.toAtlas) (J : FillingFacts D)
    (W : Window N p) (P : Region (k+1)) (a : C(P.X,↥W.U)) (pa : D.oriented P)
    (hs : Function.Surjective s)
    (chain : Built D.toAtlas p s h (fun i => W.inc.comp (a.comp (P.face i))) True) :
    ∃ M, DegreeOne M N ∧ genus M ≤ m + h := by
  obtain ⟨A,f,F⟩ := chain
  obtain ⟨t,U,ht,op,sub,ft,only,inj⟩ := F.spot trivial
  let z := A.left t
  have fz : f z = p := ft
  have unique (x) (e : f x = p) : x = z := by
    obtain ⟨y,rfl⟩ := F.confined x e
    exact congrArg A.left (only y e)
  have on := still_onto J.puncture f unique A.right
    (fun x => C₀.rightDisjoint A F.ok x t) _ (label_surj hs F.right)
  have good := C₀.body A F.ok
  have bd (i x) : f (A.hole i x) ∈ W.U := by
    change (f.comp (A.hole i)) x ∈ W.U
    rw [F.trace]
    exact (a (P.face i x)).property
  obtain ⟨E,γ,g,neat,arcs,faces,u,V,v,hv,fix⟩ := steer J.arcs good W f unique fz bd ⟨_,on⟩
  obtain ⟨w,one,L,l,hl,preserve⟩ := fill J.homology J.tubes good W P a pa E γ neat g
    ((fix hv).trans fz) u arcs (fun i => (faces i).trans (F.trace i))
  let O := U ∩ A.left ⁻¹' (V ∩ L)
  have tO : t ∈ O := ⟨ht,hv,hl⟩
  have oo : IsOpen O := op.inter ((v.inter l).preimage A.left.continuous)
  let cap := A.incl.comp A.left
  have same (x) (hx : x ∈ O) : w (cap x) = (f.comp A.left) x :=
    (preserve _ hx.2.2).trans (fix hx.2.1)
  have wi : Set.InjOn w (cap '' O) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ e
    exact congrArg cap (inj hx.1 hy.1 ((same x hx).symm.trans (e.trans (same y hy))))
  obtain ⟨b,c,d⟩ := J.localDegree A.M N w (cap t) (cap '' O) ⟨t,tO,rfl⟩
    (C₀.capOpen A F.ok O oo (fun _ x => sub x.1)) wi
    (fun y e => one y (e.trans ((same t tO).trans ft)))
  exact ⟨A.M, ⟨w,b,c,d⟩, Nat.sInf_le (s := {g | Split A.M g}) (C₀.split A F.ok)⟩

end Kirby333
