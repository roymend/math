import TensorFrontier.BoundaryGame
import TensorFrontier.OrderPlan
import TensorFrontier.InsertValue
import TensorFrontier.SplitValue

/-!
# Evaluation of a decomposition respects counting equivalence

A plan of width k uses at most k boundary variables when summing
over a vertex. For the treedepth model, charge a variable to each
root still on the recursion stack instead.
-/
noncomputable section
open Finset Function MvPolynomial
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Pattern.Logic
open Counting.Play

variable {P : Pattern} {n d k : ℕ} {U : Finset P.V} {X Y : Counting.Table n n}
  {f g : P.V → Fin n} {m : Model} {F : Type} [Field F] [CharZero F]

def read (F : Type) [Field F] [CharZero F] (X : Counting.Table n n) :=
  MvPolynomial.eval (fun a : Fin n × Fin n => (X a.1 a.2 : F))

theorem new_ends (x : P.V) {e : P.E} (h : e ∈ newEdges x U) :
    P.Lend e ∈ insert x (boundary (insert x U)) ∧
    P.Rend e ∈ insert x (boundary (insert x U)) := by
  obtain ⟨a,b⟩ := mem_sdiff.mp h
  obtain ⟨l,r⟩ := ends_live a
  have n := mt touches.mpr b
  simp only [mem_union,mem_insert] at l r ⊢
  exact ⟨l.imp_left (fun t => t.resolve_right fun p => n (Or.inl p)),
    r.imp_left (fun t => t.resolve_right fun p => n (Or.inr p))⟩

theorem eval_plan (h : P.Plan m k U) (pairing : Paired d X Y (boundary U) f g)
    (cap : k < d) (depth : m = .formula → (boundary U).card + k ≤ d) :
    read F X (value F U f) = read F Y (value F U g) := by
  induction h generalizing f g with
  | empty => simp
  | @split A B t _ _ _ cut _ _ ih jh =>
    rw [value_split F cut,value_split F cut,map_mul,map_mul]
    exact congrArg₂ (· * ·)
      (ih (pairing.sub cut.boundary_sub) cap (fun a => (Nat.add_le_add_right
        (card_le_card cut.boundary_sub) _).trans (depth a)))
      (jh (pairing.sub (by rw [union_comm];exact cut.symm.boundary_sub)) cap (fun a => by
        rw [union_comm] at depth
        exact (Nat.add_le_add_right (card_le_card cut.symm.boundary_sub) _).trans (depth a)))
  | @remove x A t no pos size _ ih =>
    have room : (boundary (insert x A)).card < d := by
      by_cases h : m = .formula
      · have := depth h
        have := pos h
        omega
      · exact (size h).trans_lt cap
    obtain ⟨π,paired⟩ := pairing.step room x
    rw [value_insert F no,value_insert F no,map_sum,map_sum]
    apply Fintype.sum_equiv π
    intro i
    rw [map_mul,map_mul]
    have smaller : (boundary A).card ≤ (boundary (insert x A)).card + 1 :=
      (card_le_card (boundary_insert (x := x))).trans (card_insert_le ..)
    refine congrArg₂ (· * ·) (ih ((paired i).sub boundary_insert)
      (by split <;> omega) ?_) ?_
    · intro same
      rw [ite_eq_left same]
      have := depth same
      have := pos same
      omega
    · rw [mon,mon,map_prod,map_prod]
      refine prod_congr rfl fun e he => ?_
      obtain ⟨l,r⟩ := new_ends x he
      simp only [read,eval_X,(paired i).weight e l r]

theorem eval_width (h : P.Width m k) (same : Counting.Indist (k+1) X Y) :
    read F X (P.polynomial F n) = read F Y (P.polynomial F n) := by
  cases isEmpty_or_nonempty (Fin n) with
  | inl e => rw [show X = Y by exact Subsingleton.elim _ _]
  | inr a =>
    let z : P.V → Fin n := fun _ => a.some
    rw [← value_full F z]
    have b : boundary (univ : Finset P.V) = ∅ := by ext;simp [boundary_iff]
    apply eval_plan (d := k+1) h.plan _ (Nat.lt_succ_self _)
    · rw [b,card_empty];omega
    · rw [b]
      exact ⟨∅,_,_,initial same,by simp⟩

end TensorFrontier.Hom.Pattern.Logic
