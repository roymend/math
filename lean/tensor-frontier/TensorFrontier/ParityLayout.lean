import TensorFrontier.CycleRounding
import TensorFrontier.PortPieceScore

/-!
# Locations of the sixteen edges of one parity test

Four six-cycles hold the four inputs. Four four-cycles hold the
auxiliary bits. The ends of each matching edge lie on opposite
families of cycles. The free contacts occupy positions 0 and 3.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity

abbrev Four := Fin 4
abbrev Six := Fin 6
abbrev Inlet := Four × Bool
abbrev Cross := (Four × Four) × Bool
abbrev Face := (Four × Six) ⊕ (Four × Four)

def vec {α : Type} (a b c d : α) : Four → α
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d

def pin (b : Bool) : Six := if b then 3 else 0

def row (i : Four) : Four → Six :=
  if i.val < 2 then vec 1 5 2 4 else vec 2 1 5 4

def col (j : Four) : Four → Four :=
  vec (vec 1 3 0 2) (vec 0 2 1 3) (vec 1 0 2 3) (vec 0 1 3 2) j

def locate : Inlet ⊕ Cross → Face
  | .inl (i,b) => .inl (i,pin b)
  | .inr ((i,j),false) => .inl (i,row i j)
  | .inr ((i,j),true) => .inr (j,col j i)

private theorem rows : ∀ i j k : Four, row i j = row i k → j = k := by decide +kernel
private theorem cols : ∀ i j k : Four, col i j = col i k → j = k := by decide +kernel
private theorem away : ∀ (i j : Four) (b : Bool), row i j ≠ pin b := by decide +kernel
private theorem ends : ∀ a b : Bool, pin a = pin b → a = b := by decide +kernel

theorem locate_inj : Function.Injective locate := by
  rintro (⟨i,b⟩|⟨⟨i,j⟩,s⟩) (⟨k,d⟩|⟨⟨k,l⟩,t⟩)
  · simp only [locate,Sum.inl.injEq,Prod.mk.injEq]
    exact fun h => ⟨h.1,ends _ _ h.2⟩
  · cases t
    · simp only [locate,Sum.inl.injEq,Prod.mk.injEq]
      exact fun h => (away k l b h.2.symm).elim
    · simp [locate]
  · cases s
    · simp only [locate,Sum.inl.injEq,Prod.mk.injEq]
      exact fun h => (away i j d h.2).elim
    · simp [locate]
  · cases s <;> cases t <;> simp only [locate,Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq]
    · rintro ⟨rfl,h⟩
      rw [rows _ _ _ h]
      simp
    · simp
    · simp
    · rintro ⟨rfl,h⟩
      rw [cols _ _ _ h]
      simp

def layout : Inlet ⊕ Cross ≃ Face :=
  Equiv.ofBijective locate ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨locate_inj,by simp [Inlet,Cross,Face,Four,Six]⟩)

def sign {m : ℕ} (i : Fin m) : Bool := decide (i.val % 2 = 1)
theorem sign_pin : ∀ b : Bool, sign (pin b) = b := by decide +kernel

theorem row_order (i : Four) (f : Six → ℝ) :
    (∑ j, f (row i j)) = f 1 + f 2 + f 4 + f 5 := by
  rw [Fin.sum_univ_four]
  fin_cases i <;> norm_num [row,vec] <;> ring

theorem col_order (j : Four) (f : Four → ℝ) :
    (∑ i, f (col j i)) = f 0 + f 1 + f 2 + f 3 := by
  rw [Fin.sum_univ_four]
  fin_cases j <;> norm_num [col,vec] <;> ring

end TensorFrontier.Cubic.Parity
