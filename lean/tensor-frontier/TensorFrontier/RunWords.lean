import TensorFrontier.MoveWord

/-!
# The step bound for a composed computation
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Hardness.Machine

variable {A B C : Type} (M : Machine A B) (N : Machine B C)
    [Fintype A] [Fintype B] [Fintype C]

theorem simulate {t k T : ℕ} {q : M.State} {l r : List M.Cell}
    {o y : List B} {z : List C}
    (first : M.run t q l r = some y)
    (second : N.eval k (o ++ y) = some z)
    (space : l.length + r.length + o.length + M.cap * t ≤ T) :
    sim M N ((2*T+4)*t + k) q l r o = some z := by
  induction t generalizing q l r o y with
  | zero => simp [run] at first
  | succ t ih =>
    rw [Nat.mul_succ] at space ⊢
    rw [run] at first
    cases e : M.transition q l.head? r.head? with
    | none =>
      simp [e] at first
      subst y
      rw [List.append_nil] at second
      have h := (stop M N k q l r o e).trans second
      unfold sim drive at h ⊢
      apply (pipe M N).fuel h
      omega
    | some a =>
      obtain ⟨p,u,v,w⟩ := a
      simp [e] at first
      obtain ⟨y,hy,rfl⟩ := first
      rw [← List.append_assoc] at second
      have sz : (u ++ l.tail).length + (v ++ r.tail).length +
          (o ++ w).length + M.cap*t ≤ T := by
        have h := M.push_le e
        simp only [List.length_append,List.length_tail]
        omega
      have h := (follow M N ((2*T+4)*t+k) q p l r u v o w e).trans (ih hy second sz)
      unfold sim drive at h ⊢
      apply (pipe M N).fuel h
      omega

theorem eval_pipe {t k : ℕ} {x : List A} {y : List B} {z : List C}
    (first : M.eval t x = some y) (second : N.eval k y = some z) :
    (pipe M N).eval ((2*(x.length+M.cap*t)+4)*t+k) x = some z := by
  have h := simulate M N (o := []) (T := x.length+M.cap*t) first second (by simp)
  simpa [sim,buf,drive,eval,pipe,Function.comp_def] using h

end TensorFrontier.Cubic.Hardness.Machine
