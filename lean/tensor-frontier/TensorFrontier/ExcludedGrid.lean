import TensorFrontier.BanksMinor
import TensorFrontier.Forest
import TensorFrontier.Vertical

/-!
# The qualitative excluded-grid theorem

The proof is internal to this project. It uses vertex Menger,
a recursive boundary decomposition, a critical horizontal linkage
and elementary finite pigeonhole arguments. The bounds are large,
but uniform in the size of the input pattern.
-/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom
open Pattern Route

variable {P : Pattern} {m n d : ℕ}

theorem grid_of_crossing (c : Route.Crossing P.Adj m d) (pos : 0 < n)
    (rows : n*n < m) (cols : Fintype.card (Fin n → Fin m) * (n*n) < d) :
    Nonempty (Minor P (adjacent n)) := by
  obtain ⟨a⟩ := c.align (Nat.zero_lt_of_lt cols)
  obtain ⟨b⟩ := Route.select a (Sweep.adjSym P) pos rows cols
  choose K h using b.make
  refine ⟨⟨K,?_,?_,?_,?_⟩⟩
  · intro u
    exact (b.coarse.ne (b.row u.2) u.1).mono (h u).base_le
  · exact fun u => Sweep.connected (h u).solid
  · intro u v x hx hy
    exact b.separate (h u) (h v) hx hy
  · rintro ⟨i,j⟩ ⟨k,l⟩ e
    change (i=k ∧ j.val+1=l.val) ∨ (j=l ∧ i.val+1=k.val) at e
    rcases e with ⟨rfl,e⟩|⟨rfl,e⟩
    · obtain ⟨x,hx,y,hy,t⟩ := (h (i,j)).up l e
      exact ⟨x,hx,y,(h (i,l)).base_le hy,t⟩
    · obtain ⟨x,hx,y,hy,t⟩ := b.horizontal j e
      exact ⟨x,(h (i,j)).base_le hx,y,(h (k,j)).base_le hy,t⟩

theorem grid_theorem : GridTheorem := by
  intro n pos
  let m := n*n+1
  let d := Fintype.card (Fin n → Fin m) * (n*n) + 1
  let k := Mesh.capacity (Square n) m d
  refine ⟨Fintype.card (Square n)*k+k,?_⟩
  intro P h
  by_cases cross : Nonempty (Route.Crossing P.Adj m d)
  · exact grid_of_crossing cross.some pos (Nat.lt_succ_self _) (Nat.lt_succ_self _)
  · exact Mesh.alternative (adjacent n) (Nat.succ_pos _) h cross

theorem exclusion (m : Model) : Exclusion m := by
  cases m with
  | formula => exact trivial
  | abp => exact forest_theorem
  | circuit => exact grid_theorem

end TensorFrontier.Hom
