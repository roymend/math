import TensorFrontier.DiagonalMinor
import TensorFrontier.ColorFeed
import TensorFrontier.CutTables

/-!
# A cut minor with arbitrary nonzero coefficients at every power

All labels internal to the two shores are fixed. The crossing labels
give the rows and columns of the minor. They may be read in different
orders on the different parties.
-/
noncomputable section
open Finset
open scoped BigOperators Classical
namespace TensorFrontier.Cubic

open OddGraph OddGraph.Color
variable {V : Type} [Fintype V] {E : V → V → Prop} {F K : Type*} [Field F] [Field K]
  {s r n : ℕ}

def two (c : V → Bool) (v : V) := if c v then A else B

def crossings (E : V → V → Prop) (c : V → Bool) :=
  Fintype.card (Cross E (two c) A B)

theorem crossing_sum (sym : ∀ i j, E i j → E j i) (c : V → Bool) :
    (∑ i, ∑ j, if E i j then cut c i j else 0) / 2 = (crossings E c:ℝ) := by
  let f (i j : V) : ℝ := if two c i = A ∧ two c j = B ∧ E i j then 1 else 0
  have split (i j : V) : (if E i j then cut c i j else 0) = f i j + f j i := by
    have iff : E j i ↔ E i j := ⟨sym j i,sym i j⟩
    by_cases e : E i j <;> cases ci : c i <;> cases cj : c j <;>
      simp [f,cut,two,bit,ci,cj,iff,e]
  have card : (crossings E c:ℝ) = ∑ i, ∑ j, f i j := by
    unfold crossings Cross
    rw [Fintype.card_subtype,← Fintype.sum_prod_type']
    simp [f]
  simp_rw [split,sum_add_distrib]
  rw [card,sum_comm (f := fun i j => f j i)]
  ring

def constant_code (E : V → V → Prop) (c : V → Color) (a b : Color) (s : ℕ) :
    Code E c a b 2 s 1 :=
  ⟨fun _ _ _ _ => 0,fun _ _ _ => Subsingleton.elim _ _⟩

theorem crossing_rank (sym : ∀ i j, E i j → E j i) (c : V → Bool)
    {T : ArrayTensor K (fun v => Fin s → Leg E 2 v)}
    (same : ∀ x, T x ≠ 0 ↔ ((graphTensor F E sym 2).power s) x ≠ 0)
    (b : Border T r) :
    2^(s*crossings E c) ≤ r := by
  let N := 2^(s*crossings E c)
  let L : Codes E (two c) 2 s N 1 1 :=
    ⟨0,makeCode E (two c) A B (by decide) s rfl,
      constant_code _ _ _ _ _,constant_code _ _ _ _ _⟩
  let f (i j : Fin N) := L.feed (i,0) (0,0) (j,0)
  have reads : TwoSides f := by
    constructor
    intro u
    cases h : two c u with
    | A => left;intro x y z;simp [f,Codes.feed,h]
    | B => right;intro x y z;simp [f,Codes.feed,h]
    | C => left;intro x y z;simp [f,Codes.feed,h]
  have live (x y : Fin N) : T (f x y) ≠ 0 ↔ x = y := by
    rw [same]
    unfold f
    rw [L.entry F sym]
    simp
  simpa only [Fintype.card_fin] using reads.bound b live

end TensorFrontier.Cubic
