import PrimeBounds.Tables

/-! # Presenting a source tensor by a weighted sum of basis vectors -/
noncomputable section
open OAI.MatrixMultiplication OAI.LinearAlgebra.SpectralBooks
open SiteTensor Filter
open scoped Classical BigOperators
namespace PrimeBounds
variable {K X A B I : Type} [Field K] [MetricSpace X]
variable {P : SpectralPlacementPrices K X}

variable [Fintype A] [Fintype B] {v : View X A} {w : View X B} {a : A → K} {b : B → K}
    {q r : ℝ}

/-- The type A parametrizes terms. This permits a very sparse diagonal
to be indexed by one label. Only a forward implication for local access
is needed. -/
def Supply (P : SpectralPlacementPrices K X) (v : View X A) (a : A → K) (q : ℝ) : Prop :=
  ∀ᶠ S : Finset X in atTop, ∃ (T : Raw.{0} S K) (u : A → ∀ i, T.Leg i),
    P.price T Subtype.val ≤ q ∧
    (∀ i x y, u x i = u y i → v i.val x y) ∧
    ∀ h : (∀ i, T.Leg i) → K, ∑ t, T.coeff t * h t = ∑ x, a x * h (u x)

theorem Table.supply (h : Table P v a q) : Supply P v a q := by
  filter_upwards [h] with S ⟨g,hg,eq⟩
  refine ⟨g.raw a,g.ix,eq.le,fun j x y => (hg j x y).mp,?_⟩
  intro f
  apply Eq.symm
  refine Fintype.sum_equiv g.ix _ _ ?_
  intro x
  change _ = a (g.ix.symm (g.ix x)) * _
  rw [Equiv.symm_apply_apply]

theorem Supply.weaken (h : Supply P v a q) (hle : q ≤ r) : Supply P v a r := by
  filter_upwards [h] with S ⟨T,u,hT,hu,he⟩
  exact ⟨T,u,hT.trans hle,hu,he⟩

theorem Supply.as (h : Supply P v a q) {v' : View X A} {a' : A → K}
    (hv : ∀ x i j, v x i j → v' x i j) (ha : ∀ i, a i = a' i) :
    Supply P v' a' q := by
  rw [← funext ha]
  filter_upwards [h] with S ⟨T,u,hT,hu,he⟩
  exact ⟨T,u,hT,fun j x y hx => hv _ _ _ (hu j x y hx),he⟩

theorem Supply.pair [Nonempty X] (ha : Supply P v a q) (hb : Supply P w b r) :
    Supply P (View.pair v w) (fun z => a z.1 * b z.2) (q+r) := by
  filter_upwards [ha,hb,eventually_nonempty] with S ⟨T,u,hT,hu,ht⟩ ⟨U,f,hU,hf,he⟩ hs
  have : Nonempty S := hs.to_subtype
  refine ⟨T.mul U,fun x j => (u x.1 j,f x.2 j),
    (Cost.mul_le P Subtype.val T U).trans (add_le_add hT hU), ?_,?_⟩
  · intro i x y h
    exact ⟨hu i _ _ (congrArg Prod.fst h),hf i _ _ (congrArg Prod.snd h)⟩
  · intro g
    let F (s : ∀ i,T.Leg i) (t : ∀ i,U.Leg i) : K := g (fun i => (s i,t i))
    calc
      _ = ∑ s, ∑ t, T.coeff s * U.coeff t * F s t := by
        rw [← Fintype.sum_prod_type']
        exact Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow S T.Leg U.Leg) _ _ (fun _ => rfl)
      _ = _ := by
        simp only [Fintype.sum_prod_type,mul_assoc,← Finset.mul_sum]
        rw [ht]
        apply Finset.sum_congr rfl
        intro x _
        rw [he]

def shared (p : I → X) : View X A :=
  fun x a b => ∀ i, p i = x → a = b

theorem broadcast (P : SpectralPlacementPrices K X) [Fintype I] [Nonempty I]
    (p : I → X) (A : Type) [Fintype A] [Nonempty A] :
    Supply P (shared p) (fun _ : A => 1)
      (P.diagonal (Finset.univ.image p) * Real.logb 2 (Fintype.card A)) := by
  filter_upwards [eventually_ge_atTop (Finset.univ.image p)] with S hS
  let j (i : I) : S := ⟨p i,hS (Finset.mem_image_of_mem p (Finset.mem_univ _))⟩
  let T := Raw.diagonal I K A
  let e : (I → A) ≃ (∀ i,(T.group j).Leg i) := groupIndexEquiv j T.Leg
  refine ⟨T.group j,fun a => e (fun _ => a),?_,?_,?_⟩
  · rw [← P.group]
    exact (Cost.diagonal P p A).le
  · intro s x y h i hi
    exact congrFun h ⟨i,Subtype.ext hi⟩
  · intro h
    have he : (T.group j).coeff = fun x => ∑ a : A,
        if x = e (fun _ => a) then (1:K) else 0 := by
      funext x
      apply Finset.sum_congr rfl
      intro a _
      congr 1
      exact propext (e.symm_apply_eq (x := x) (y := fun _ => a))
    rw [he]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp

/-- A pair of sites sharing a label. -/
theorem wireCost (P : SpectralPlacementPrices K X) (x y : X) (A : Type)
    [Fintype A] [Nonempty A] :
    Supply P (fun s a b => (x = s → a = b) ∧ (y = s → a = b))
      (fun _ : A => 1) (dist x y * Real.logb 2 (Fintype.card A)) := by
  have h := broadcast P ![x,y] A
  rw [← P.price_binaryDiagonal_eq, P.wire] at h
  exact h.as (fun _ _ _ h => ⟨h 0,h 1⟩) (fun _ => rfl)

/-- A triple of sites sharing a label. -/
theorem tripleCost (P : SpectralPlacementPrices K X) (x y z : X) (A : Type)
    [Fintype A] [Nonempty A] :
    Supply P (fun s a b => (x = s → a = b) ∧ (y = s → a = b) ∧ (z = s → a = b))
      (fun _ : A => 1) (P.diagonal {x,y,z} * Real.logb 2 (Fintype.card A)) := by
  have h := broadcast P ![x,y,z] A
  have he : Finset.univ.image ![x,y,z] = {x,y,z} := by
    rw [show (Finset.univ : Finset (Fin 3)) = {0,1,2} by decide]
    simp
  rw [he] at h
  exact h.as (fun _ _ _ h => ⟨h 0,h 1,h 2⟩) (fun _ => rfl)

end PrimeBounds
