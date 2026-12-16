import TensorFrontier.Rank
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

/-!
# Three groups of vertices in the complement of an odd cycle

The first and third groups in the matrix product have m elements.
The middle group consists of the last vertex. Thus the shared index
between the first and third groups is the largest one.
-/
noncomputable section
open scoped Classical
namespace TensorFrontier.OddGraph

abbrev Vertex (m : ℕ) := Fin (2*m+1)

/-- Both orientations of the edges of the complement. -/
def Adj {m : ℕ} (i j : Vertex m) : Prop :=
  i.val ≠ j.val ∧ i.val+1 ≠ j.val ∧ j.val+1 ≠ i.val ∧
  ¬(i.val = 0 ∧ j.val = 2*m) ∧ ¬(j.val = 0 ∧ i.val = 2*m)

theorem sym {m : ℕ} (i j : Vertex m) : Adj i j → Adj j i := by
  unfold Adj; omega

def tensor (F : Type*) [Field F] (m d : ℕ) :=
  graphTensor F (@Adj m) sym d

def tau (F : Type*) [Field F] (m d : ℕ) := (tensor F m d).exponent d

inductive Color | A | B | C deriving DecidableEq
open Color

def color {m : ℕ} (v : Vertex m) :=
  if v.val < m then A else if v.val < 2*m then B else C

abbrev Cross {V : Type} (E : V → V → Prop) (g : V → Color) (a b : Color) :=
  {e : V × V // g e.1 = a ∧ g e.2 = b ∧ E e.1 e.2}

abbrev Block (m : ℕ) := Cross (@Adj m) color

variable {m : ℕ}

@[simp] theorem isA (v : Vertex m) : color v = A ↔ v.val < m := by
  unfold color; split_ifs <;> simp_all
@[simp] theorem isB (v : Vertex m) : color v = B ↔ m ≤ v.val ∧ v.val < 2*m := by
  unfold color; split_ifs <;> simp_all
@[simp] theorem isC (v : Vertex m) : color v = C ↔ v.val = 2*m := by
  unfold color; split_ifs <;> simp_all <;> omega

private def linkAB (hm : 2 ≤ m) :
    Block m A B ≃ {e : Fin m × Fin m // e ≠ (⟨m-1,by omega⟩,⟨0,by omega⟩)} where
  toFun := fun ⟨⟨i,j⟩,h⟩ => by
    simp only [isA,isB,Adj] at h
    exact ⟨(⟨i.val,by omega⟩,⟨j.val-m,by omega⟩), by
      simp only [ne_eq,Prod.mk.injEq,Fin.mk.injEq]; omega⟩
  invFun := fun ⟨⟨i,j⟩,h⟩ => by
    simp only [ne_eq,Prod.mk.injEq,Fin.ext_iff] at h
    exact ⟨(⟨i.val,by omega⟩,⟨j.val+m,by omega⟩),by
      simp only [isA,isB,Adj]; omega⟩
  left_inv := by
    rintro ⟨⟨i,j⟩,h⟩
    simp only [isA,isB,Adj] at h
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext <;> dsimp
    omega
  right_inv := by
    rintro ⟨⟨i,j⟩,h⟩
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext <;> dsimp
    omega

private def linkAC (hm : 2 ≤ m) : Block m A C ≃ Fin (m-1) where
  toFun := fun ⟨⟨i,j⟩,h⟩ => by
    simp only [isA,isC,Adj] at h
    exact ⟨i.val-1,by omega⟩
  invFun := fun i =>
    ⟨(⟨i.val+1, by omega⟩,⟨2*m,by omega⟩),by have hi := i.isLt; simp [Adj]; omega⟩
  left_inv := by
    rintro ⟨⟨i,j⟩,h⟩
    simp only [isA,isC,Adj] at h
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
  right_inv := by intro i; apply Fin.ext; dsimp

private def linkCB (hm : 2 ≤ m) : Block m C B ≃ Fin (m-1) where
  toFun := fun ⟨⟨i,j⟩,h⟩ => by
    simp only [isC,isB,Adj] at h
    exact ⟨j.val-m,by omega⟩
  invFun := fun i =>
    ⟨(⟨2*m, by omega⟩,⟨i.val+m,by omega⟩),by have hi := i.isLt; simp [Adj]; omega⟩
  left_inv := by
    rintro ⟨⟨i,j⟩,h⟩
    simp only [isC,isB,Adj] at h
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
  right_inv := by intro i; apply Fin.ext; dsimp; omega

theorem counts (hm : 2 ≤ m) :
    Fintype.card (Block m A B) = m^2-1 ∧ Fintype.card (Block m A C) = m-1 ∧
      Fintype.card (Block m C B) = m-1 := by
  rw [Fintype.card_congr (linkAB hm),Fintype.card_congr (linkAC hm),
    Fintype.card_congr (linkCB hm)]
  simp [Ne,Fintype.card_subtype_compl,pow_two]

end TensorFrontier.OddGraph
