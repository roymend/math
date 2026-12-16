import TensorFrontier.ParityMaximum
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Making the number of appearances exactly regular

Use one clone of each variable per appearance. Each original equation
is repeated 4r times. At any given repetition index, every occurrence
of an original variable reads the very same clone. If a variable has
d occurrences, swap its occurrence index with the first digit of the
repetition index in a product of sizes d and 4r/d.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity

abbrev Places (n : ℕ) := Fin n × Four

structure Bounded (B n : ℕ) where
  Key : Type
  degree : Key → Fin B
  pos : Places n ≃ Σ k, Fin ((degree k).val+1)

namespace Bounded
variable {B n r : ℕ} (h : Nat.factorial B ∣ r)

abbrev Rank (d : Fin B) := Fin (d.val+1)

include h in
def digits (d : Fin B) : Slots r ≃ Rank d × Fin (r/(d.val+1) * 4) :=
  Fintype.equivOfCardEq (by
    have dvd : d.val+1 ∣ r := dvd_trans (Nat.dvd_factorial (by omega) d.isLt) h
    simp only [Slots,Rank,Four,Fintype.card_prod,Fintype.card_fin]
    rw [← mul_assoc,Nat.mul_div_cancel' dvd])

def exchange (d : Fin B) (i : Rank d) (t : Slots r) : Rank d × Slots r :=
  ((digits h d t).1,(digits h d).symm (i,(digits h d t).2))

theorem back (d : Fin B) (i : Rank d) (t : Slots r) :
    exchange h d (exchange h d i t).1 (exchange h d i t).2 = (i,t) := by
  simp [exchange]

variable (P : Bounded B n)
abbrev Entries := Σ x, Rank (P.degree x)

def flip (p : P.Entries × Slots r) : P.Entries × Slots r :=
  let z := exchange h (P.degree p.1.1) p.1.2 p.2
  (⟨p.1.1,z.1⟩,z.2)

theorem twice : Function.Involutive (P.flip h) := by
  rintro ⟨⟨x,i⟩,t⟩
  dsimp [flip]
  rw [back]

def swap : P.Entries × Slots r ≃ P.Entries × Slots r :=
  ⟨P.flip h,P.flip h,P.twice h,P.twice h⟩

def repeatAt : Fin n × Slots r ≃ Fin (n * 4) × Fin r where
  toFun := fun (q,i,j) => (finProdFinEquiv (q,j),i)
  invFun := fun (p,i) => ((finProdFinEquiv.symm p).1,i,(finProdFinEquiv.symm p).2)
  left_inv := by rintro ⟨q,i,j⟩; simp
  right_inv := by
    rintro ⟨p,i⟩
    exact Prod.ext (finProdFinEquiv.apply_symm_apply p) rfl

def align : ((Fin (n * 4) × Fin r) × Four) ≃ (Places n × Slots r) where
  toFun := fun (q,i) => (((repeatAt.symm q).1,i),(repeatAt.symm q).2)
  invFun := fun ((q,i),t) => (repeatAt (q,t),i)
  left_inv := by rintro ⟨q,i⟩; simp
  right_inv := by rintro ⟨⟨q,i⟩,t⟩; simp

def copy : Form (Fin (n * 4)) r :=
  align.trans <| (prodCongr P.pos (Equiv.refl _)).trans <|
    (P.swap h).trans <| prodCongr (P.pos.symm.trans finProdFinEquiv) (Equiv.refl _)

end Bounded

end TensorFrontier.Cubic.Parity
