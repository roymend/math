import TensorFrontier.TypeInjection
import TensorFrontier.Build

/-! # Formula cost for an injection sum with a bounded number of types -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj.Cover

open MvPolynomial
variable {A X T F σ : Type} [Fintype A] [Fintype X] [Fintype T] [Field F]
  {s n r : ℕ}

def typeCost (n r s : ℕ) :=
  (n+1)^(r+1) * (n*((r+1)*(s+1+1)+1)+1+1)

theorem build_placement [Infinite F] (t : A → T) (W : X → T → MvPolynomial σ F)
    (hx : Fintype.card X ≤ n) (ht : Fintype.card T ≤ r)
    (hw : ∀ i j, Build .formula ∅ s (W i j)) :
    Build .formula ∅ (typeCost n r s) (placement t W) := by
  cases isEmpty_or_nonempty (A ↪ X) with
  | inl h =>
    rw [placement,Fintype.sum_empty]
    exact (Build.nil _).relax (Nat.zero_le _)
  | inr h =>
    obtain ⟨z⟩ := h
    obtain ⟨y,a,eq⟩ := place_grid t W z
    have wb (i : X) (j : Option T) : Build .formula ∅ s (blank W i j) := by
      cases j with
      | none => exact (Build.unit _).relax (Nat.zero_le _)
      | some j => exact hw i j
    have hL (u) : Build .formula ∅ (n*((r+1)*(s+1+1)+1)) (layer (blank W) (y u)) := by
      unfold layer
      refine (Build.product (by decide) univ _ (s := (r+1)*(s+1+1)) ?_).relax ?_
      · intro i _
        refine (Build.sum univ _ (fun j _ => (wb i j).scale (y u j))).relax ?_
        rw [card_univ,Fintype.card_option]
        gcongr
      · rw [card_univ]
        gcongr
    rw [eq]
    refine (Build.sum univ _ (fun u _ => (hL u).scale (a u))).relax ?_
    rw [card_univ]
    simp only [Grid,Fintype.card_fun,Fintype.card_fin,Fintype.card_option,typeCost]
    gcongr
    all_goals omega

end TensorFrontier.Hom.Inj.Cover
