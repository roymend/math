import TensorFrontier.SingleSieve

/-! # An explicit counting-width lower bound for one biclique, on simple graphs -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Rectangular.OnePattern

open TensorFrontier.Hom.Inj
open TensorFrontier.Hom.Inj.Parity (Row Matrix Letter Palette compatible Correct parity_game
  slide move_twice alphabet unpack zero_test translated impossible unitBit)
variable {k d n m : ℕ}
variable (L : Sites k n) (R : Sites k m) (o : Fin k)

theorem clean :
    0 < colorfulCount L R o 0 := by
  let x (i : Fin k) := L.atName (i,unpack.symm 0)
  let y (i : Fin k) := R.atName (i,unpack.symm 0)
  have h : visible L R o 0 x y := by
    refine ⟨fun i j => ⟨_,_,rfl,rfl,zero_test _ _⟩,fun p => ⟨p,mem_univ _,?_⟩⟩
    simp [tags,colors,x,y,Sites.color]
  unfold colorfulCount
  refine sum_pos' (fun _ _ => sum_nonneg (fun _ _ => by split <;> simp)) ⟨x,mem_univ _,?_⟩
  refine sum_pos' (fun _ _ => by split <;> simp) ⟨y,mem_univ _,?_⟩
  rw [ite_eq_left h]
  exact zero_lt_one

theorem twisted :
    colorfulCount L R o (unitBit o 1) = 0 := by
  refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => ite_eq_right ?_
  intro h
  have pick (i : Fin k) : ∃ u v a b, L.atName (i,a) = x u ∧ R.atName (i,b) = y v := by
    obtain ⟨⟨u,v⟩,_,t⟩ := h.2 (i,i)
    obtain ⟨⟨r,a⟩,⟨s,b⟩,hx,hy,_⟩ := h.1 u v
    have eq : (L.shade o (x u),R.shade o (y v)) = (i,i) := Option.some.inj t
    rw [← hx,← hy,Sites.color,Sites.color] at eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨u,v,a,b,hx,hy⟩
  choose u v a b p q using pick
  apply impossible o a b
  rintro ⟨i,j⟩
  obtain ⟨z,w,hz,hw,t⟩ := h.1 (u i) (v j)
  rw [L.atName.injective (hz.trans (p _).symm),R.atName.injective (hw.trans (q _).symm)] at t
  exact t

theorem lower (room : d+1 < k) (l : k*2^k ≤ n) (r : k*2^k ≤ m) :
    ¬ SimpleWidth d (fun X : Counting.Table n m => (complete k).hom X) := by
  intro h
  have card : Fintype.card (Parity.Name k) = k*2^k := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,alphabet_size]
  obtain ⟨x⟩ := Function.Embedding.nonempty_of_card_le
    (by rwa [card,Fintype.card_fin] : Fintype.card (Parity.Name k) ≤ Fintype.card (Fin n))
  obtain ⟨y⟩ := Function.Embedding.nonempty_of_card_le
    (by rwa [card,Fintype.card_fin] : Fintype.card (Parity.Name k) ≤ Fintype.card (Fin m))
  let L : Sites k n := ⟨x⟩
  let R : Sites k m := ⟨y⟩
  let o : Fin k := ⟨0,by omega⟩
  have e : colorfulCount L R o 0 = colorfulCount L R o (unitBit o 1) := by
    rw [← extract,← extract]
    exact sum_congr rfl fun W _ => congrArg (_ * ·)
      (h _ _ (binary L R o 0 W) (binary L R o _ W) (twins L R o _ W room))
  exact (clean L R o).ne' (e.trans (twisted L R o))

end TensorFrontier.Hom.Rectangular.OnePattern
