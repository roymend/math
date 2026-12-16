import TensorFrontier.CoverSum
import TensorFrontier.ProfileInjections

/-!
# A vertex cover plus one variable suffices for counting width

Bijections between the images of the cover are obtained one coordinate
at a time. A single further variable reads all incident weights of
any remaining vertex. Rows and columns use this same variable in
separate tests.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj.Cover
open Counting.Play
variable {A B I X Y : Type} [Fintype B] [Fintype I] [Fintype X]
  {n m d : ℕ} {G : Pattern} {S : Finset (Fin d)}
  {e f : Counting.Env d n m} {U V : Counting.Table n m}

theorem reweight (Z W : X → Y → ℚ) (t : I → Finset B)
    (x x' : A ↪ X) (y y' : B ↪ Y) (u : Equiv.Perm X)
    (a : ∀ i, u (x i) = x' i) (b : ∀ c j, Z c (y j) = W (u c) (y' j)) :
    placement t (weights Z x y) = placement t (weights W x' y') := by
  let p : Equiv.Perm (I ↪ X) := ⟨shift u,shift u.symm,shift_cancel u,shift_cancel u.symm⟩
  have rng (v : X) : u v ∈ Set.range x' ↔ v ∈ Set.range x := by
    constructor
    · rintro ⟨i,h⟩
      exact ⟨i,u.injective ((a i).trans h)⟩
    · rintro ⟨i,rfl⟩
      exact ⟨i,(a i).symm⟩
  apply Fintype.sum_equiv p
  intro z
  refine prod_congr rfl fun i _ => ?_
  change weights Z x y (z i) _ = weights W x' y' (u (z i)) _
  simp only [weights,rng,b]

variable (P : Pins G)

theorem same_branch (h : Same S U V e f) (fresh : S.card < d)
    {x x' : ↥P.L ↪ Fin n} {y y' : ↥P.R ↪ Fin m}
    (l : Records S e f Sum.inl x x') (r : Records S e f Sum.inr y y') :
    branch P U x y = branch P V x' y' := by
  obtain ⟨u,a,b⟩ := read_rows h fresh l r
  obtain ⟨v,c,t⟩ := read_cols h fresh l r
  unfold branch
  rw [reweight U V _ x x' y y' u a b,
    reweight (flip U) (flip V) _ y y' x x' v c (fun j i => t i j)]
  simp only [center,b,a]

theorem width (h : Simple G) (size : P.L.card + P.R.card < d) (c : ℚ) :
    Counting.WidthLE d (fun X : Counting.Table n m => c * evaluate G X) := by
  intro U V eq
  change c * evaluate G U = c * evaluate G V
  rw [branches P U h,branches P V h]
  have countL : Fintype.card ↥P.L = P.L.card := Fintype.card_coe _
  have countR : Fintype.card ↥P.R = P.R.card := Fintype.card_coe _
  obtain ⟨p,b⟩ := (left U V d).injections Sum.inl_injective ↥P.L (initial eq)
    (by rw [card_empty];omega)
  refine congrArg (c * ·) (Fintype.sum_equiv p _ _ fun x => ?_)
  obtain ⟨T,e,f,r,le,_,l⟩ := b x
  rw [card_empty] at le
  obtain ⟨q,w⟩ := (right U V d).injections Sum.inr_injective ↥P.R r (by omega)
  refine Fintype.sum_equiv q _ _ fun y => ?_
  obtain ⟨W,g,j,s,v,z,t⟩ := w y
  exact same_branch P s (by omega) (l.larger z) t

end TensorFrontier.Hom.Inj.Cover
