import TensorFrontier.Anchors

/-!
# Lifting a bijection on injections to one on all permutations

The permutation chosen on columns may depend on the row permutation.
This is needed when the logic replies depend on previous coordinates.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Rectangular

theorem lift_cut {A : Type} [Fintype A] (T : Finset A) (f : Equiv.Perm (↥T ↪ A)) :
    ∃ u : Equiv.Perm (Equiv.Perm A), ∀ p, cut T (u p) = f (cut T p) := by
  choose t ht using fun x : ↥T ↪ A =>
    Equiv.Perm.exists_extending_pair x (f x) x.injective (f x).injective
  let u (p : Equiv.Perm A) := (t (cut T p)) * p
  have eq (p) : cut T (u p) = f (cut T p) := Function.Embedding.ext (ht _)
  have inj : Function.Injective u := by
    intro p r e
    have a := congrArg (cut T) e
    rw [eq,eq] at a
    unfold u at e
    rw [f.injective a] at e
    exact mul_left_cancel e
  exact ⟨Equiv.ofBijective u ⟨inj,Finite.surjective_of_injective inj⟩,eq⟩

open Counting.Play
variable {n m d : ℕ} {X Y : Counting.Table n m} {S : Finset (Fin d)} {e f : Counting.Env d n m}
  {U L : Finset (Fin n)} {V R : Finset (Fin m)} {p r : Moves n m}

theorem lift_anchors (h : Same S X Y e f)
    (size : S.card + U.card + V.card ≤ d) :
    ∃ ψ : Equiv.Perm (Moves n m), ∀ g, ∃ T e' f',
      Same T X Y e' f' ∧ Extends S e f T e' f' ∧ Anchored U V g (ψ g) T e' f' := by
  have l : Fintype.card ↥U = U.card := Fintype.card_coe _
  have c : Fintype.card ↥V = V.card := Fintype.card_coe _
  obtain ⟨u,a⟩ := (left X Y d).injections Sum.inl_injective ↥U h (by omega)
  obtain ⟨P,iP⟩ := lift_cut U u
  have next (x : Equiv.Perm (Fin n)) :
      ∃ Q : Equiv.Perm (Equiv.Perm (Fin m)), ∀ y, ∃ T e' f',
        Same T X Y e' f' ∧ Extends S e f T e' f' ∧ Anchored U V (x,y) (P x,Q y) T e' f' := by
    obtain ⟨T,g,j,t,b,w,r⟩ := a (cut U x)
    obtain ⟨v,z⟩ := (right X Y d).injections Sum.inr_injective ↥V t (by omega)
    obtain ⟨Q,iQ⟩ := lift_cut V v
    refine ⟨Q,fun y => ?_⟩
    obtain ⟨W,o,p,s,_,e',f'⟩ := z (cut V y)
    refine ⟨W,o,p,s,w.trans e',?_⟩
    simpa only [Anchored,iP,iQ] using And.intro (r.larger e') f'
  choose Q H using next
  let ψ (a : Moves n m) : Moves n m := (P a.1,Q a.1 a.2)
  have inj : Function.Injective ψ := by
    rintro ⟨a,b⟩ ⟨x,y⟩ t
    have e : a = x := P.injective (congrArg Prod.fst t)
    subst x
    exact Prod.ext rfl ((Q a).injective (congrArg Prod.snd t))
  exact ⟨Equiv.ofBijective _ ⟨inj,Finite.surjective_of_injective inj⟩,fun g => H g.1 g.2⟩

theorem couple (a : Paired d X Y U V p r) (L : Finset (Fin n)) (R : Finset (Fin m))
    (size : U.card+V.card+(U.card+L.card)+(V.card+R.card) ≤ d) :
    ∃ ψ : Equiv.Perm (Moves n m), ∀ g,
      (Agrees U V p g ↔ Agrees U V r (ψ g)) ∧ Paired d X Y L R g (ψ g) := by
  obtain ⟨S,e,f,h,w⟩ := a
  obtain ⟨T,b,t,z⟩ := w.trim h
  obtain ⟨ψ,H⟩ := lift_anchors t (U := U ∪ L) (V := V ∪ R)
    (Nat.le_trans (Nat.add_le_add (Nat.add_le_add b (card_union_le ..)) (card_union_le ..)) size)
  refine ⟨ψ,fun g => ?_⟩
  obtain ⟨D,e',f',s,y,v⟩ := H g
  have prim : Anchored U V p r D e' f' := ⟨z.1.larger y,z.2.larger y⟩
  exact ⟨same_spots s prim (v.sub subset_union_left subset_union_left),
    D,e',f',s,v.sub subset_union_right subset_union_right⟩

theorem start (h : Counting.Indist d X Y) :
    Paired d X Y ∅ ∅ (1 : Moves n m) 1 :=
  ⟨_,_,_,initial h,fun i => isEmptyElim i,fun i => isEmptyElim i⟩

end TensorFrontier.Hom.Rectangular
