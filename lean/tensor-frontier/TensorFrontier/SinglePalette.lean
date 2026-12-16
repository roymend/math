import TensorFrontier.MatchingWidth
import TensorFrontier.RectSchedule

/-! # A zero-one parity test with one position per color and letter -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Rectangular.OnePattern

open TensorFrontier.Hom.Inj
open TensorFrontier.Hom.Inj.Parity (Row Matrix Letter Palette compatible Correct parity_game
  slide move_twice alphabet unpack zero_test translated impossible unitBit)
variable {k d n m : ℕ}

def Binary (X : Counting.Table n m) := ∀ x y, X x y = 0 ∨ X x y = 1

def SimpleWidth (d : ℕ) (f : Counting.Table n m → ℚ) :=
  ∀ X Y, Binary X → Binary Y → Counting.Indist d X Y → f X = f Y

structure Sites (k n : ℕ) where
  atName : Parity.Name k ↪ Fin n

namespace Sites
variable (L : Sites k n) (o : Fin k)

def act (D : Matrix k) (x : Fin n) :=
  if h : x ∈ Set.range L.atName then L.atName (Parity.move D h.choose) else x

theorem on_name (D : Matrix k) (a : Parity.Name k) :
    L.act D (L.atName a) = L.atName (Parity.move D a) := by
  have h : L.atName a ∈ Set.range L.atName := ⟨a,rfl⟩
  simp only [act,dite_eq_left h,L.atName.injective h.choose_spec]

theorem back (D : Matrix k) (x : Fin n) : L.act D (L.act D x) = x := by
  by_cases h : x ∈ Set.range L.atName
  · obtain ⟨a,rfl⟩ := h
    rw [on_name,on_name,move_twice]
  simp [act,h]

def shade (x : Fin n) : Fin k :=
  if h : x ∈ Set.range L.atName then h.choose.1 else o

theorem color (a : Parity.Name k) : L.shade o (L.atName a) = a.1 := by
  have h : L.atName a ∈ Set.range L.atName := ⟨a,rfl⟩
  simp only [shade,dite_eq_left h,L.atName.injective h.choose_spec]

def palette : Palette k n where
  shade := L.shade o
  send D := ⟨L.act D,L.act D,L.back D,L.back D⟩
  depends D E x e := by
    change L.act D x = L.act E x
    by_cases h : x ∈ Set.range L.atName
    · obtain ⟨a,rfl⟩ := h
      rw [color] at e
      rw [on_name,on_name]
      simp [Parity.move,slide,e]
    simp [act,h]

end Sites

variable (L : Sites k n) (R : Sites k m)

def edge (c : Row k) (x : Fin n) (y : Fin m) :=
  ∃ a b, L.atName a = x ∧ R.atName b = y ∧ compatible c a b

def colors (o : Fin k) (x : Fin n) (y : Fin m) : Pair k :=
  (L.shade o x,R.shade o y)

def sample (o : Fin k) (c : Row k) (W : Finset (Pair k)) : Counting.Table n m :=
  fun x y => if edge L R c x y ∧ enabled W (some (colors L R o x y)) then 1 else 0

theorem binary (o : Fin k) (c : Row k) (W : Finset (Pair k)) :
    Binary (sample L R o c W) := by
  intro i j
  unfold sample
  split <;> simp

theorem twins (o : Fin k) (c : Row k) (W : Finset (Pair k)) (room : d+1 < k) :
    Counting.Indist d (sample L R o 0 W) (sample L R o c W) := by
  refine parity_game o (L.palette o) (R.palette o) c room _ _ ?_
  intro D h x y t
  change D (L.shade o x) (R.shade o y) = D (R.shade o y) (L.shade o x) at t
  suffices edge L R 0 x y ∧ enabled W (some (colors L R o x y)) ↔
      edge L R c (L.act D x) (R.act D y) ∧
        enabled W (some (colors L R o (L.act D x) (R.act D y))) by
    exact if_congr this rfl rfl
  have eq (a b) (f : L.atName a = x) (g : R.atName b = y) :
      compatible 0 a b ↔ compatible c (Parity.move D a) (Parity.move D b) := by
    apply translated h
    rwa [← f,← g,Sites.color,Sites.color] at t
  constructor
  · rintro ⟨⟨a,b,f,g,v⟩,w⟩
    refine ⟨⟨Parity.move D a,Parity.move D b,by rw [← f,Sites.on_name],
      by rw [← g,Sites.on_name],(eq _ _ f g).mp v⟩,?_⟩
    rw [← f,← g,Sites.on_name,Sites.on_name,colors,Sites.color,Sites.color]
    rw [← f,← g,colors,Sites.color,Sites.color] at w
    exact w
  rintro ⟨⟨a,b,f,g,v⟩,w⟩
  have r : L.atName (Parity.move D a) = x := by rw [← Sites.on_name,f,Sites.back]
  have s : R.atName (Parity.move D b) = y := by rw [← Sites.on_name,g,Sites.back]
  refine ⟨⟨_,_,r,s,(eq _ _ r s).mpr (by rwa [move_twice,move_twice])⟩,?_⟩
  rw [← r,← s,colors,Sites.color,Sites.color]
  rw [← f,← g,colors,Sites.color,Sites.color] at w
  exact w

end TensorFrontier.Hom.Rectangular.OnePattern
