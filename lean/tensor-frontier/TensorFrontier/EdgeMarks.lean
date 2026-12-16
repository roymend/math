import TensorFrontier.EdgeAnnotate
import TensorFrontier.EdgeInterpretation
import TensorFrontier.PairViews

/-!
# Recovering the local incidence information from the two counters
-/
noncomputable section
open scoped Classical
namespace TensorFrontier.Cubic.Parity.Projection.EdgeList

open Finset Hardness Hardness.Rows

open Ports

variable {D n w : ℕ} {X Y : Type}

def mark (same : Bool) (u v : Count D) : Bounded.Mark D :=
  if h : same = true ∧ 0 < u.1.val ∧ u.2.val < u.1.val ∧ v.2.val < u.1.val then
    some ⟨⟨u.1.val-1,by have := u.1.isLt;omega⟩,⟨u.2.val,by change _ < (u.1.val - 1) + 1; omega⟩,
      ⟨v.2.val,by change _ < (u.1.val - 1) + 1; omega⟩⟩
  else none

def packedSlot (S : Endpoints D n) (z : Σ i, Bounded.Rank (S.degree i)) :=
  pack D ((S.degree z.1).val+1) z.2.val

theorem mark_slot (S : Endpoints D n) (z t : Σ i, Bounded.Rank (S.degree i)) :
    mark (decide (z.1 = t.1)) (packedSlot S z) (packedSlot S t) = S.pairInfo z t := by
  rcases z with ⟨i,u⟩
  rcases t with ⟨j,v⟩
  by_cases e : j = i
  · subst j
    have hd : (S.degree i).val+1 ≤ D := (S.degree i).isLt
    have hu : u.val < (S.degree i).val+1 := u.isLt
    have hv : v.val < (S.degree i).val+1 := v.isLt
    have eq (j : Bounded.Rank (S.degree i)) :
        packedSlot S ⟨i,j⟩ = (⟨(S.degree i).val+1,Nat.lt_succ_of_le hd⟩,⟨j.val,Nat.lt_succ_of_le (lt_of_lt_of_le j.isLt hd).le⟩) := by
      apply Prod.ext <;> apply Fin.ext
      · exact min_eq_left hd
      · exact min_eq_left (lt_of_lt_of_le j.isLt hd).le
    rw [eq u,eq v]
    simp only [mark,decide_true,Nat.zero_lt_succ,hu,hv, and_self,dite_true,Endpoints.pairInfo]
    rfl
  · simp [mark,e,Ne.symm e,Endpoints.pairInfo]

theorem packed_edge (f : Fin n → Address w) (h : ∀ a, degree f a ≤ D) (x : Fin n) :
    packedSlot (ends f h) ((ends f h).slots x) = info D f x := by
  change pack D ((deg f h (vertex f x)).val+1) (Ports.order f x) = _
  rw [size,name_vertex]
  rfl

theorem mark_edge (f : Fin n → Address w) (h : ∀ a, degree f a ≤ D) (x y : Fin n) :
    mark (decide (f x = f y)) (info D f x) (info D f y) =
      (ends f h).pairInfo ((ends f h).slots x) ((ends f h).slots y) := by
  rw [← packed_edge f h x, ← packed_edge f h y, ← mark_slot]
  have eq : ((ends f h).slots x).1 = ((ends f h).slots y).1 ↔ f x = f y := by
    change vertex f x = vertex f y ↔ _
    rw [vertex_eq,name_vertex]
  simp only [eq]

def coincides (same : Bool) (s t : Count D) : Bool :=
  same && decide (s.2 = t.2)

theorem edge_eq (f : Fin n → Address w) (h : ∀ a, degree f a ≤ D) (x y : Fin n) :
    coincides (decide (f x = f y)) (info D f x) (info D f y) = decide (x = y) := by
  have valid (i : Fin n) : Ports.order f i ≤ D := (lower f i).le.trans (h _)
  rw [Bool.eq_iff_iff]
  simp only [coincides,Bool.and_eq_true,decide_eq_true_eq,info,pack,Fin.ext_iff,cap,
    min_eq_left (valid x),min_eq_left (valid y)]
  constructor
  · rintro ⟨e,ho⟩
    exact congrArg Fin.val (unique f e ho)
  · intro e
    cases Fin.ext e
    exact ⟨rfl,rfl⟩

end TensorFrontier.Cubic.Parity.Projection.EdgeList
