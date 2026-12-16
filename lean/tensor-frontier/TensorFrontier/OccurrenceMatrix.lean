import TensorFrontier.OccurrenceScore
import TensorFrontier.ParityProgram

/-!
# Computing the regular incidence relation from bounded labels

A matrix entry records whether two positions use the same variable
and, if so, the number of occurrences and their ranks in that list.
No variable name belongs to the alphabet.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity

namespace Bounded
variable {B n r : ℕ} (h : Nat.factorial B ∣ r) (P : Bounded B n)

abbrev Mark (B : ℕ) := Option (Σ d : Fin B, Rank d × Rank d)

def mark : P.Entries → P.Entries → Mark B
  | ⟨x,i⟩,⟨y,j⟩ =>
    if e : y = x then some ⟨P.degree x,i,e ▸ j⟩ else none

def decodeMark (t s : Slots r) : Mark B → Bool
  | none => false
  | some ⟨d,i,j⟩ => decide (exchange h d i t = (j,s))

theorem check (a b : P.Entries) (t s : Slots r) :
    decodeMark h t s (P.mark a b) = true ↔ P.flip h (a,t) = (b,s) := by
  rcases a with ⟨x,i⟩
  rcases b with ⟨y,j⟩
  by_cases e : y = x
  · subst y
    simp [mark,decodeMark,flip,Prod.ext_iff]
  · simp only [mark,dite_eq_right e,decodeMark,Bool.false_eq_true,false_iff]
    intro k
    exact e (congrArg (fun z : P.Entries × Slots r => z.1.1) k).symm

abbrev expanded (n : ℕ) := Fin (n*4)

def entry (z : expanded n) : P.Entries := P.pos (finProdFinEquiv.symm z)

theorem correct (q : Fin n) (t : Slots r) (i : Four) (z : expanded n) (s : Slots r) :
    decodeMark h t s (P.mark (P.pos (q,i)) (P.entry z)) = true ↔
      P.copy h (repeatAt (q,t),i) = (z,s) := by
  rw [check]
  let f := prodCongr (P.pos.symm.trans finProdFinEquiv) (Equiv.refl (Slots r))
  have g : f.symm (z,s) = (P.entry z,s) := rfl
  rw [← g,Equiv.eq_symm_apply,copy,trans_apply,located]
  rfl

abbrev Record (B r : ℕ) := Slots r × (Four → Mark B)

def record (j : expanded n × Fin r) (z : expanded n) : Record B r :=
  let a := repeatAt.symm j
  (a.2,fun i => P.mark (P.pos (a.1,i)) (P.entry z))

def interpret (v : Record B r) : Signal r := fun i p =>
  decodeMark h v.1 p.1 (v.2 i.1) && decide (i.2 = p.2)

theorem interpret_record (j : expanded n × Fin r) (z : expanded n) :
    interpret h (P.record j z) = (P.copy h).signals j z := by
  obtain ⟨⟨q,t⟩,rfl⟩ := repeatAt.surjective j
  funext i p
  apply Bool.eq_iff_iff.mpr
  simp only [Form.query,interpret,record,symm_apply_apply,Bool.and_eq_true,correct,
    decide_eq_true_eq]

end Bounded

end TensorFrontier.Cubic.Parity
