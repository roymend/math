import TensorFrontier.RectShadow

/-!
# Removing names outside the original block

Erasing a free name assigned to a dummy index must account
for summands that never used it. Merely setting a single
occurrence to zero would not treat all summands correctly.
We erase a set of names by induction, respecting shadowing.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Rectangular

namespace Restriction
open TensorFrontier.Hom.Sym (Name Γ R Expr Term Assign init collect Described ix Fixes moves)
open MvPolynomial
variable {n m d k : ℕ} {F : Type} [Field F]
variable [CharZero F]
variable {i : Name (n+m)} {U V S T : Finset (Name (n+m))} {p : Moves n m}
  {x y : R F (n+m)} {u v : Value n m F} {f : Term F (n+m)}

theorem unused_entry {j : Name (n+m)} (a : Assign (n+m))
    (l : i.1 = false) (r : j.1 = true)
    (bad : ¬ (live n m (i.1,a i) ∧ live n m (j.1,a j))) :
    shadow n m F (Sym.entry F i j a) = 0 := by
  funext X
  have t : Square.square X (a i) (a j) = 0 := by
    by_contra e
    apply bad
    rw [l,r]
    exact Square.real_positions _ _ e
  rw [Sym.entry,shadow_X,t]
  simp

theorem erase (h : Expr .circuit k S f) (D : Finset (Name (n+m))) :
    ∃ g : Term F (n+m), Expr .circuit k (S \ D) g ∧
      ∀ a : Assign (n+m), (∀ i ∈ S, i ∈ D → ¬ live n m (i.1,a i)) →
        shadow n m F (f a) = shadow n m F (g a) := by
  induction h generalizing D with
  | const => exact ⟨_,.const ..,fun _ _ => rfl⟩
  | add _ _ ih jh =>
    obtain ⟨g,c,w⟩ := ih D
    obtain ⟨t,r,e⟩ := jh D
    exact ⟨_,.add c r,fun a u => by simp only [Pi.add_apply,map_add,w a u,e a u]⟩
  | scale b _ ih =>
    obtain ⟨g,c,w⟩ := ih D
    exact ⟨_,.scale b c,fun a u => by simp only [map_mul,w a u]⟩
  | mul no _ _ ih jh =>
    obtain ⟨g,c,w⟩ := ih D
    obtain ⟨t,r,e⟩ := jh D
    exact ⟨_,.mul no c r,fun a u => by simp only [Pi.mul_apply,map_mul,w a u,e a u]⟩
  | @times k S f i j a b l r _ ih =>
    by_cases bad : i ∈ D ∨ j ∈ D
    · refine ⟨_,.const _ _ 0,fun u t => ?_⟩
      have z : ¬ (live n m (i.1,u i) ∧ live n m (j.1,u j)) :=
        fun x => bad.elim (fun h => t i a h x.1) (fun h => t j b h x.2)
      simp only [Pi.mul_apply,map_mul,unused_entry u l r z,mul_zero,map_zero]
    obtain ⟨g,c,w⟩ := ih D
    exact ⟨_,.times (mem_sdiff.mpr ⟨a,fun u => bad (.inl u)⟩)
      (mem_sdiff.mpr ⟨b,fun u => bad (.inr u)⟩) l r c,
      fun u t => by simp only [Pi.mul_apply,map_mul,w u t]⟩
  | @change k S T f e side sub _ ih =>
    obtain ⟨g,c,w⟩ := ih (S.filter fun i => e i ∈ D)
    refine ⟨_,.change e side ?_ c,fun a t => w (a ∘ e) ?_⟩
    · intro i hi
      obtain ⟨x,y⟩ := mem_sdiff.mp hi
      exact mem_sdiff.mpr ⟨sub i x,fun v => y (mem_filter.mpr ⟨x,v⟩)⟩
    intro i hi u
    have z := t _ (sub i hi) (mem_filter.mp u).2
    rwa [side] at z
  | @bind k S i f out pos b _ ih =>
    obtain ⟨g,c,w⟩ := ih (D.erase i)
    have z : insert i S \ D.erase i = insert i (S \ D) := by
      ext x
      by_cases e : x = i <;> simp [e]
    rw [z] at c
    refine ⟨_,.bind (fun h => out (mem_sdiff.mp h).1) pos
      (fun e => (card_le_card sdiff_subset).trans (b e)) c,fun a t => ?_⟩
    rw [collect,collect,map_sum,map_sum]
    refine sum_congr rfl fun u _ => w _ ?_
    intro j hj v
    obtain ⟨ne,b⟩ := mem_erase.mp v
    rw [Function.update_of_ne ne]
    exact t j ((mem_insert.mp hj).resolve_left ne) b

end Restriction

end TensorFrontier.Hom.Rectangular
