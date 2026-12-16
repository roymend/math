import TensorFrontier.RectCodes
import TensorFrontier.RectCompilation

/-!
# Restriction of square circuits to a rectangular block

Unroll the circuit to a common depth, sending each variable outside
the block to zero. Using the same depth for all children makes the
operation equivariant even if the original levels are noncanonical.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Rectangular

namespace Restriction
open TensorFrontier.Hom.Sym (Name Γ R Expr Term Assign init collect Described ix Fixes moves)
open MvPolynomial
variable {n m d k : ℕ} {F : Type} [Field F]
open _root_.TensorFrontier.Hom.Rectangular.Tree

abbrev Alphabet (F : Type) (n m : ℕ) := Label F (Fin n) (Fin m)
abbrev Source (F : Type) (n m : ℕ) := Sym.Input F (n+m)

def clip : Source F n m → Alphabet F n m
  | .inl c => .inl c
  | .inr (i,j) =>
    match finSumFinEquiv.symm i,finSumFinEquiv.symm j with
    | .inl a, .inr b => .inr (a,b)
    | _, _ => .inl 0

theorem clip_move (p : Moves n m) (x : Source F n m) :
    clip (Sym.change (lift p) x) = change p (clip x) := by
  rcases x with c|⟨i,j⟩
  · rfl
  obtain ⟨u,rfl⟩ := (finSumFinEquiv (m := n) (n := m)).surjective i
  obtain ⟨v,rfl⟩ := (finSumFinEquiv (m := n) (n := m)).surjective j
  simp only [Sym.change,Sum.map_inr,Sym.atCell,lift_apply]
  cases u <;> cases v <;> simp [clip,change]

def pad : (d : ℕ) → Source F n m → Layer (Alphabet F n m) d
  | 0, x => tip (clip x)
  | d+1, x => fork false {pad d x}

theorem pad_move (p : Moves n m) (d : ℕ) (x : Source F n m) :
    subst (change p) (pad d x) = pad d (Sym.change (lift p) x) := by
  induction d with
  | zero => rw [pad,pad,subst_tip,clip_move]
  | succ d ih => rw [pad,pad,subst_fork,Multiset.map_singleton,ih]

variable (D : Sym.DAG F (n+m))

def roll : (d : ℕ) → D.G → Layer (Alphabet F n m) d
  | 0, _ => tip (.inl 0)
  | d+1, g => fork (D.op g) ((D.inputs g).map (pad d) + (D.children g).map (roll d))

theorem roll_move (p : Moves n m) (d : ℕ) (g : D.G) :
    subst (change p) (roll D d g) = roll D d (D.lift (lift p) g) := by
  induction d generalizing g with
  | zero => rfl
  | succ d ih =>
    rw [roll,roll,D.op_eq,D.inputs_eq,D.children_eq,subst_fork,Multiset.map_add,
      Multiset.map_map,Multiset.map_map,Multiset.map_map,Multiset.map_map]
    congr 2
    · exact Multiset.map_congr rfl (fun x _ => pad_move p d x)
    exact Multiset.map_congr rfl (fun w _ => ih w)

variable [CharZero F]

theorem clip_read (X : Counting.Table n m) (x : Source F n m) :
    read F X (leaf (clip x)) = read F (Square.square X) (Sym.leaf x) := by
  rcases x with c|⟨i,j⟩
  · simp [clip,leaf,Sym.leaf,read]
  obtain ⟨u,rfl⟩ := (finSumFinEquiv (m := n) (n := m)).surjective i
  obtain ⟨v,rfl⟩ := (finSumFinEquiv (m := n) (n := m)).surjective j
  cases u <;> cases v <;> simp [clip,leaf,Sym.leaf,read,Square.square,Square.entry]

theorem pad_read (X : Counting.Table n m) (d : ℕ) (x : Source F n m) :
    read F X (fold leaf (pad d x)) = read F (Square.square X) (Sym.leaf x) := by
  induction d with
  | zero => exact clip_read X x
  | succ d ih => simpa [pad,fold_fork,join] using ih

theorem roll_read (X : Counting.Table n m) (g : D.G) (h : D.level g < d) :
    read F X (fold leaf (roll D d g)) = read F (Square.square X) (D.val g) := by
  induction d generalizing g with
  | zero => omega
  | succ d ih =>
    rw [roll,fold_fork,D.computes g]
    have i : (D.inputs g).map (read F X ∘ (fold leaf ∘ pad d)) =
        (D.inputs g).map (read F (Square.square X) ∘ Sym.leaf) :=
      Multiset.map_congr rfl (fun x _ => pad_read X d x)
    have c : (D.children g).map (read F X ∘ (fold leaf ∘ roll D d)) =
        (D.children g).map (read F (Square.square X) ∘ D.val) :=
      Multiset.map_congr rfl fun w hw => ih w ((D.earlier g w hw).trans_le (by omega))
    cases D.op g <;>
      simp only [Sym.combine,join,Bool.false_eq_true,↓reduceIte,Multiset.map_add,
        Multiset.map_map,Multiset.prod_add,Multiset.sum_add,map_mul,map_add,
        map_multiset_prod,map_multiset_sum,i,c]

end Restriction

end TensorFrontier.Hom.Rectangular
