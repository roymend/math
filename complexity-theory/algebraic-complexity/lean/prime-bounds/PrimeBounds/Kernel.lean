import PrimeBounds.Supply

/-! # Sitewise factorization is a restriction -/
noncomputable section
open OAI.MatrixMultiplication OAI.LinearAlgebra.SpectralBooks
open SiteTensor Filter
open scoped Classical BigOperators
namespace PrimeBounds
variable {K X A B I : Type} [Field K] [MetricSpace X]
variable {P : SpectralPlacementPrices K X}

variable {v : View X A} {w : View X B} {q r : ℝ} {k l : A → B → K}

def LocalAt (v : View X A) (w : View X B) (x : X) (k : A → B → K) : Prop :=
  ∀ a a' b b', v x a a' → w x b b' → k a b = k a' b'

def Factors (v : View X A) (w : View X B) (k : A → B → K) : Prop :=
  ∀ᶠ S : Finset X in atTop, ∃ L : (i : ↥S) → A → B → K,
    (∀ i, LocalAt v w i.val (L i)) ∧ ∀ a b, k a b = ∏ i, L i a b

omit [MetricSpace X] in
theorem site (x : X) (h : LocalAt v w x k) : Factors v w k := by
  filter_upwards [eventually_ge_atTop ({x} : Finset X)] with S hS
  let j : S := ⟨x,hS (Finset.mem_singleton_self _)⟩
  refine ⟨fun i a b => if i = j then k a b else 1,?_,?_⟩
  · intro i a a' b b' ha hb
    dsimp only
    split
    · subst i
      exact h _ _ _ _ ha hb
    · rfl
  · intro a b
    simp

omit [MetricSpace X] in
theorem Factors.mul (h : Factors v w k) (g : Factors v w l) :
    Factors v w (fun a b => k a b * l a b) := by
  filter_upwards [h,g] with S ⟨L,hL,he⟩ ⟨M,hM,hf⟩
  refine ⟨fun i a b => L i a b * M i a b,?_,?_⟩
  · intro i a a' b b' ha hb
    dsimp only
    rw [hL i _ _ _ _ ha hb,hM i _ _ _ _ ha hb]
  · intro a b
    rw [he,hf,Finset.prod_mul_distrib]

theorem descend {D E : Type} (f : A → D) (g : B → E) (k : A → B → K)
    (h : ∀ a a' b b', f a = f a' → g b = g b' → k a b = k a' b') :
    ∃ m : D → E → K, ∀ a b, m (f a) (g b) = k a b := by
  let p (x : D) (y : E) (z : A × B) := f z.1 = x ∧ g z.2 = y
  refine ⟨fun x y => if hz : ∃ z, p x y z then k hz.choose.1 hz.choose.2 else 0,?_⟩
  intro a b
  have hz : ∃ z, p (f a) (g b) z := ⟨(a,b),rfl,rfl⟩
  dsimp only
  rw [dite_eq_left hz]
  exact h _ _ _ _ hz.choose_spec.1 hz.choose_spec.2

variable [Nonempty X] [Fintype B] {a : A → K} {b : B → K}

theorem Table.bound (ha : Table P v a q) (hb : Supply P w b r)
    (hk : Factors v w k) (he : ∀ x, a x = ∑ y, b y * k x y) : q ≤ r := by
  obtain ⟨S,⟨g,hg,eg⟩,⟨T,u,hT,hu,eu⟩,⟨L,hL,el⟩,hS⟩ :=
    (ha.and (hb.and (hk.and eventually_nonempty))).exists
  have : Nonempty S := hS.to_subtype
  let _ : DecidableEq (↥S) := fun _ _ => Classical.propDecidable _
  choose M hM using fun i : S => descend (fun x => g.ix x i) (fun y => u y i) (L i)
    (fun x x' y y' hx hy => hL i _ _ _ _ ((hg i _ _).mp hx) (hu i _ _ hy))
  rw [← eg]
  apply le_trans _ hT
  apply Cost.mono
  refine ⟨M,fun z => ?_⟩
  change a (g.ix.symm z) = ∑ y, T.coeff y * ∏ i, M i (z i) (y i)
  obtain ⟨x,rfl⟩ := g.ix.surjective z
  rw [Equiv.symm_apply_apply,he]
  apply Eq.symm
  convert eu (fun y => ∏ i, M i (g.ix x i) (y i)) using 2
  all_goals first | exact Subsingleton.elim .. | simp only [hM,el] |
    exact congrArg (@Finset.univ (∀ i, T.Leg i)) (Subsingleton.elim _ _)

theorem Table.unique (ha : Table P v a q) (hb : Table P v a r) : q = r := by
  obtain ⟨S,⟨g,hg,eg⟩,⟨f,hf,ef⟩,hS⟩ := (ha.and (hb.and eventually_nonempty)).exists
  have : Nonempty S := hS.to_subtype
  let _ : DecidableEq (↥S) := fun _ _ => Classical.propDecidable _
  have mono (g f : Grid S A) (hg : g.rep Subtype.val v) (hf : f.rep Subtype.val v) :
      P.price (g.raw a) Subtype.val ≤ P.price (f.raw a) Subtype.val := by
    apply Cost.mono
    refine ⟨fun i x y => if ∃ z, g.ix z i = x ∧ f.ix z i = y then 1 else 0, fun x => ?_⟩
    obtain ⟨u,rfl⟩ := g.ix.surjective x
    change a (g.ix.symm (g.ix u)) = ∑ y, a (f.ix.symm y) * ∏ i,
      if ∃ z, g.ix z i = g.ix u i ∧ f.ix z i = y i then 1 else 0
    have eq (y : ∀ i, f.dim i) :
        (∀ i, ∃ z, g.ix z i = g.ix u i ∧ f.ix z i = y i) ↔ f.ix u = y := by
      constructor
      · intro h
        funext i
        obtain ⟨z,h1,h2⟩ := h i
        exact ((hf i _ _).mpr ((hg i _ _).mp h1)).symm.trans h2
      · rintro rfl i
        exact ⟨u,rfl,rfl⟩
    simp only [Fintype.prod_boole,eq,mul_ite,mul_one,mul_zero]
    simp
  rw [← eg,← ef]
  exact le_antisymm (mono g f hg hf) (mono f g hf hg)

end PrimeBounds
