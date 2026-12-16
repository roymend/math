import TensorFrontier.OccurrenceMatrix

/-!
# The padded bounded-occurrence word

For fixed B and r, padding replaces the equation table by a table
with a constant number of rows and columns per equation. The only
input data in its mixed entries are the marks on occurrence pairs.
No parity solution or auxiliary graph is encoded.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity

open Hardness
namespace Bounded
variable {B n r ℓ : ℕ} (h : Nat.factorial B ∣ r) (P : Bounded B n)

abbrev Entry (B r ℓ : ℕ) :=
  (GatePoint × GatePoint × Bool) ⊕ (WheelPoint r ℓ × WheelPoint r ℓ × Bool) ⊕
    (GatePoint × WheelPoint r ℓ × Bool × Record B r)

abbrev Alphabet (B r ℓ : ℕ) := Tag ⊕ Bool × Entry B r ℓ

def table : Point (expanded n) r ℓ → Point (expanded n) r ℓ → Entry B r ℓ
  | .inl (q,a), .inl (s,b) => .inl (a,b,decide (q = s))
  | .inr (x,a), .inr (y,b) => .inr (.inl (a,b,decide (x = y)))
  | .inl (q,a), .inr (x,b) => .inr (.inr (a,b,false,P.record q x))
  | .inr (x,b), .inl (q,a) => .inr (.inr (a,b,true,P.record q x))

def readCell : Entry B r ℓ → Cell r ℓ
  | .inl v => .inl v
  | .inr (.inl v) => .inr (.inl v)
  | .inr (.inr (a,b,d,v)) => .inr (.inr (a,b,d,interpret h v))

theorem table_eq (u v : Point (expanded n) r ℓ) :
    readCell h (P.table u v) = (P.copy h).cell u v := by
  rcases u with ⟨q,a⟩|⟨x,a⟩ <;> rcases v with ⟨s,b⟩|⟨y,b⟩ <;>
    simp [table,readCell,Form.cell,interpret_record]

def convert : Alphabet B r ℓ → Letter r ℓ
  | .inl tag => .inl tag
  | .inr (d,c) => .inr (d,readCell h c)

abbrev size (n r ℓ : ℕ) := Form.extent (n*4) r ℓ

def padded (r ℓ : ℕ) (p : Parameter) : List (Alphabet B r ℓ) :=
  List.replicate (size n r ℓ) (.inl none) ++
    p.1.map (fun b => .inl (some (true,b))) ++
    p.2.map (fun b => .inl (some (false,b))) ++
    (List.finRange (size n r ℓ * size n r ℓ)).map fun k =>
      let t : Fin (size n r ℓ) × Fin (size n r ℓ) := finProdFinEquiv.symm k
      .inr (decide (t.1 = t.2),P.table (numbering (n*4) r ℓ t.1) (numbering (n*4) r ℓ t.2))

theorem compile (p : Parameter) :
    (P.padded r ℓ p).map (convert h) = (P.copy h).word ℓ p := by
  simp only [padded,Form.word, List.map_append,List.map_replicate,List.map_map,
    Function.comp_def,convert,table_eq]

end Bounded

end TensorFrontier.Cubic.Parity
