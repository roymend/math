import TensorFrontier.PlugNetwork

/-! # Simplicity, and a one-query description of every mate -/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic

namespace Girth
variable {g : ℕ} {X V : Type}

open Node

variable (G : Network V) (D : Plug X)

theorem only_zero {x : Node} {i j : Letter} (he : entry.symm (x,i) = .inl j) :
    i = 0 := by
  have e : (x,i) = entry (.inl j) := (symm_apply_eq ..).mp he
  exact congrArg Prod.snd e

theorem old_simple (v : V) (x : Node) :
    Function.Injective ((replace G D).dst (old v x)) := by
  intro i j he
  change (start G D v (entry.symm (x,i))).1 = (start G D v (entry.symm (x,j))).1 at he
  cases ei : entry.symm (x,i) with
  | inl k =>
    rw [ei] at he
    cases ej : entry.symm (x,j) with
    | inl l => exact (only_zero ei).trans (only_zero ej).symm
    | inr a => rw [ej] at he; simp [start,port,old,inner] at he
  | inr a =>
    rw [ei] at he
    cases ej : entry.symm (x,j) with
    | inl l => rw [ej] at he; simp [start,port,old,inner] at he
    | inr b =>
      rw [ej] at he
      have e : a = b := by
        obtain ⟨l,u⟩ := a
        obtain ⟨r,w⟩ := b
        simpa [start,inner] using he
      exact (Prod.mk.inj (entry.symm.injective (ei.trans (e ▸ ej.symm)))).2

theorem simple (hs : D.Simple) : (replace G D).Simple := by
  rintro ⟨v,x|⟨l,z⟩⟩
  · exact old_simple G D v x
  intro i j e
  change (resume D v l z i).1 = (resume D v l z j).1 at e
  unfold resume at e
  split_ifs at e with h k
  · exact h.2.trans k.2.symm
  · simp [port,old,inner] at e
  · simp [port,old,inner] at e
  · exact hs z (by simpa [inner] using e)

inductive Access (X V : Type)
  | fixed (p : Port (Vertex V X))
  | source (p : Port V)

def request : Port (Vertex V X) → Access X V
  | ((v,.inl x),i) =>
    match entry.symm (x,i) with
    | .inl j => .source (v,j)
    | .inr (l,b) => .fixed (inner v l (!b,D.origin),0)
  | ((v,.inr (l,z)),i) => .fixed (resume D v l z i)

def reply : Access X V → Port (Vertex V X)
  | .fixed p => p
  | .source p => port (G.mate p).1 (.inl (G.mate p).2)

theorem one_query (p : Port (Vertex V X)) :
    (replace G D).mate p = reply G (request D p) := by
  rcases p with ⟨⟨v,x|⟨l,z⟩⟩,i⟩
  · change start G D v (entry.symm (x,i)) = _
    rw [request]
    rcases entry.symm (x,i) with j | ⟨l,b⟩ <;> rfl
  · rfl

end Girth

end TensorFrontier.Cubic
