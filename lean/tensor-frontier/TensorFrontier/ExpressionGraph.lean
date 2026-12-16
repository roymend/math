import TensorFrontier.FragmentProduct
import TensorFrontier.FragmentNames
import TensorFrontier.FragmentBind

/-!
# Each expression is a linear combination of bounded fragments

Summing an unused name contributes exactly the host order. Thus no
isolated vertex is ever introduced, even in a partially evaluated term.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Sym

open MvPolynomial
variable {n : ℕ} {F : Type} [Field F] {π ρ : Γ n}
  {S T U : Finset (Name n)} {m : Model} {k b : ℕ}
variable {i j : Name n} {f g : Term F n} {p q : R F n}

open Fragment

inductive Expansion (m : Model) (k : ℕ) (S : Finset (Name n)) : Term F n → Prop
  | basic {D : Fragment n} : D.Bounded m k S → Expansion m k S (D.term F)
  | add {f g : Term F n} : Expansion m k S f → Expansion m k S g → Expansion m k S (f+g)
  | scale {f : Term F n} (c : F) : Expansion m k S f → Expansion m k S (fun a => C c * f a)

namespace Expansion

theorem const (c : F) : Expansion m k S (fun _ => C c) := by
  simpa [Fragment.unit_value] using
    (scale c (.basic (D := Fragment.unit n) unit_bound) :
      Expansion m k S (fun a => C c * (Fragment.unit n).term F a))

theorem by_fragment {D : Fragment n} (a : Expansion m k S f) (h : D.Bounded m k S)
    (ok : m ≠ .abp ∨ IsEmpty D.V) : Expansion m k S (f * D.term F) := by
  induction a with
  | basic b =>
    rw [← join_value]
    exact .basic (b.join h ok)
  | add _ _ i j =>
    rw [add_mul]
    exact .add i j
  | scale c _ i =>
    convert scale c i using 1
    funext t
    exact mul_assoc ..

theorem mul (a : Expansion m k S f) (b : Expansion m k S g)
    (ok : m ≠ .abp) : Expansion m k S (f*g) := by
  induction b with
  | basic h => exact a.by_fragment h (.inl ok)
  | add _ _ i j =>
    rw [mul_add]
    exact .add i j
  | scale c _ i =>
    convert scale c i using 1
    funext t
    exact mul_left_comm ..

theorem change (a : Expansion m k S f) (e : Name n → Name n) (s : ∀ i, (e i).1 = i.1)
    (sub : ∀ i ∈ S, e i ∈ T) : Expansion m k T (fun x => f (x ∘ e)) := by
  induction a with
  | basic h =>
    rw [← relabel_value s]
    exact .basic (h.relabel s sub)
  | add _ _ i j => exact .add i j
  | scale c _ i => exact .scale c i

theorem bind (a : Expansion m (if m = .formula then k-1 else k) (insert i S) f)
    (pos : m = .formula → 0 < k) (bd : m ≠ .formula → S.card ≤ k) :
    Expansion m k S (collect i f) := by
  induction a with
  | @basic D h =>
    by_cases p : D.Mentions i
    · rw [← bind_value p]
      exact .basic (h.bind p pos bd)
    rw [unused_value p]
    exact .scale _ (.basic ((h.unused p).larger (by split <;> omega)))
  | add _ _ l r =>
    convert add l r using 1
    funext t
    simp [collect,sum_add_distrib]
  | scale c _ l =>
    convert scale c l using 1
    funext t
    simp [collect,Finset.mul_sum]

end Expansion

theorem Expr.graphs (h : Expr m k S f) : Expansion m k S f := by
  induction h with
  | const => exact Expansion.const _
  | add _ _ i j => exact .add i j
  | scale c _ i => exact .scale c i
  | mul ok _ _ i j => exact i.mul j ok
  | @times k S f i j x y r c _ h =>
    rw [← edge_value r c]
    exact h.by_fragment (Fragment.edge_bound r c x y) (Or.inr (inferInstanceAs (IsEmpty Empty)))
  | change e s t _ h => exact h.change e s t
  | bind _ pos bd _ h => exact h.bind pos bd


end TensorFrontier.Hom.Sym
