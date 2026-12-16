import TensorFrontier.RectAverages
import TensorFrontier.SymmetricProducts

/-! # Sums and products of a symmetric multiset of gate values -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Rectangular

namespace Restriction
open TensorFrontier.Hom.Sym (Name Γ R Expr Term Assign init collect Described ix Fixes moves)
open MvPolynomial
variable {n m d k : ℕ} {F : Type} [Field F]
variable [CharZero F]
variable {i : Name (n+m)} {U V S T : Finset (Name (n+m))} {p : Moves n m}
  {x y : R F (n+m)} {u v : Value n m F} {f : Term F (n+m)}
variable {B : Multiset (Value n m F)}

def StableAt (S : Finset (Name (n+m))) (B : Multiset (Value n m F)) :=
  ∀ p : Moves n m, Fixes S (lift p) → B.map (move p) = B

omit [Field F] [CharZero F] in
theorem stability {L : Finset (Fin n)} {H : Finset (Fin m)}
    (l : Holds (rows n m F).bag L B) (r : Holds (cols n m F).bag H B) :
    StableAt (pack L H) B := by
  intro p a
  obtain ⟨u,v⟩ := pack_fixes L H p a
  have w := congrArg ((cols n m F).bag.move (fun _ => p.2)) (l _ u)
  rw [r _ v] at w
  simp only [Sym.Action.bag,Multiset.map_map] at w
  exact w

theorem powers (h : StableAt S B) (t : ℕ) :
    (B.map (fun v => average n m S (v^t))).sum = (B.map (fun v => v^t)).sum := by
  rw [show B.map (fun v => average n m S (v^t)) =
      (B.map (fun v => v^t)).map (average n m S) from (Multiset.map_map ..).symm,
    ← map_multiset_sum]
  apply stays
  intro p a
  change rotation p (B.map (fun v => v^t)).sum = _
  rw [map_multiset_sum,Multiset.map_map]
  apply congrArg Multiset.sum
  have z := congrArg (Multiset.map (fun x => x^t)) (h p a)
  rw [Multiset.map_map] at z
  exact (Multiset.map_congr rfl (fun x _ => map_pow (rotation p) x t)).trans z

def Brief (k w : ℕ) (v : Value n m F) := ∃ T,
  Active n m T ∧ T.card ≤ w ∧ v ∈ algebra F n m k T

theorem averaged_power {w : ℕ} (s : Active n m S) (b : S.card ≤ w)
    (h : Brief (w+w) w v) (r : ℕ) :
    average n m S (v^r) ∈ algebra F n m (w+w) S := by
  obtain ⟨T,a,t,e⟩ := h
  have u : Active n m (S ∪ T) := by
    intro i hi
    exact (mem_union.mp hi).elim (s i) (a i)
  exact eliminate subset_union_left u ((card_union_le ..).trans (Nat.add_le_add b t))
    (enlarge ((algebra F n m _ T).pow_mem e r) subset_union_right)

theorem assembled {w : ℕ} (s : Active n m S) (b : S.card ≤ w)
    (h : StableAt S B) (e : ∀ v ∈ B, Brief (w+w) w v) (op : Bool) :
    merge op B ∈ algebra F n m (w+w) S := by
  let A := algebra F n m (w+w) S
  have sums (r : ℕ) : (B.map (fun x => x^r)).sum ∈ A := by
    rw [← powers h]
    have aux (L : Multiset (Value n m F)) (a : ∀ v ∈ L, Brief (w+w) w v) :
        (L.map (fun x => average n m S (x^r))).sum ∈ A := by
      induction L using Multiset.induction_on with
      | empty => simp
      | cons v L ih =>
        rw [Multiset.map_cons,Multiset.sum_cons]
        exact A.add_mem (averaged_power s b (a _ (Multiset.mem_cons_self ..)) r)
          (ih (fun _ hv => a _ (Multiset.mem_cons_of_mem hv)))
    exact aux B e
  have eq : merge op B = join op B := by
    funext X
    let g := Pi.evalRingHom (fun _ : Counting.Table n m => F) X
    change join op (B.map g) = g (join op B)
    cases op <;> simp [join,map_multiset_sum,map_multiset_prod]
  rw [eq]
  cases op
  · simpa [join] using sums 1
  exact Sym.product_of_powers A B sums

end Restriction

end TensorFrontier.Hom.Rectangular
