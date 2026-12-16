import TensorFrontier.RectProducts
import TensorFrontier.RectWidth

/-!
# A symmetric circuit with an explicit bound

The four relevant counts are the numbers of possible images of
the two pinned sets and the numbers of occurring types on the two
unpinned parts. Only the latter pair must be bounded by constants.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Rectangular

open MvPolynomial
variable {X Y F I A B : Type} [Field F] {s t d : ℕ}

open Inj.Cover Inj.Saturated
namespace Wired
variable {J : Type} {N k : ℕ}
  {l : Rearrange X Y → Equiv.Perm I} {r : Rearrange X Y → Equiv.Perm J}
  {Z : I → J → Poly F X Y} {U : Finset I} {V : Finset J}

def part (N k : ℕ) :=
  times (times (bundle N (bundle N 6))
    (assignment N k (times (weight N) (bundle N 6)))) (assignment N k (weight N))

def cost (N k b : ℕ) := times 1 (bundle b (bundle b (part N k)))

variable [Fintype I] [Fintype J] [Infinite F] {b : ℕ}

def Counts (M : I → J → Bool) (U : Finset I) (V : Finset J) (k b : ℕ) :=
  (univ.image (kind M U V)).card ≤ k ∧
  (univ.image (neighbors (Function.swap M) V U)).card ≤ k ∧
  Fintype.card (↥U ↪ I) ≤ b ∧ Fintype.card (↥V ↪ J) ≤ b

theorem assemble (h : Wired l r Z) (M : I → J → Bool)
    (p : Fintype.card I ≤ N) (q : Fintype.card J ≤ N)
    (t : RowOnly M U V) (e : Counts M U V k b) (c : F) :
    Built (trivialMotion X Y Unit) (cost N k b)
      (fun _ => C c * orbit M (Function.uncurry Z)) := by
  obtain ⟨L,R,u,v⟩ := e
  have a := (card_le_univ U).trans p
  have j := (card_le_univ V).trans q
  let ρ := branches l r U V
  have left := place_range (ρ := ρ) (l := l) (kind M U V)
    (rest U (Function.Embedding.refl I))
    (fun i => dense Z U V i.1.2 i.2) p L (h.left_weight U V q)
  have right := place_range (ρ := ρ) (l := r) (neighbors (Function.swap M) V U)
    (rest V (Function.Embedding.refl J))
    (fun i => weights (flip Z) i.2 i.1.2) q R (h.right_weight V a)
  have w := ((((h.center M a j).mul left).mul right).sum v).sum u
  rw [expand M Z U V t]
  exact (Built.constant _ c).mul w

theorem budgets {z : ℕ → ℕ} (t : Moderate z) (k : ℕ) : Moderate (fun n => cost n k (z n)) := by
  have mul {f g} (u : Moderate f) (v : Moderate g) : Moderate (fun n => times (f n) (g n)) :=
    (Moderate.const 1).add ((Moderate.const 2).mul
      (((Moderate.const 3).mul (u.add v)).add (Moderate.const 1)))
  have pack {f g} (u : Moderate f) (v : Moderate g) :
      Moderate (fun n => bundle (f n) (g n)) :=
    (u.add (Moderate.const 1)).mul (v.add (Moderate.const 1))
  have grid {g} (v : Moderate g) : Moderate (fun n => assignment n k (g n)) :=
    pack ((Moderate.id.add (Moderate.const 1)).pow (k+1))
      (mul (pack Moderate.id (pack (Moderate.const (k+1))
        (mul ((Moderate.const 3).mul (v.add (Moderate.const 1))) (Moderate.const 1))))
        (Moderate.const 1))
  have e := pack Moderate.id (Moderate.const 6)
  have w : Moderate weight := (Moderate.const 3).mul (e.add (Moderate.const 1))
  exact mul (Moderate.const 1) (pack t (pack t
    (mul (mul (pack Moderate.id e) (grid (mul w e))) (grid w))))

end Wired

end TensorFrontier.Hom.Rectangular
