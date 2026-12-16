import TensorFrontier.Avoid

/-! # Simultaneous routing in the absence of an ordered crossing -/
noncomputable section
open Finset
open scoped Classical
namespace TensorFrontier.Route
variable {V : Type} {E D : V → V → Prop} {U A B S T L R : Finset V}
  {x y z : V} {k n : ℕ}
variable {h d r m N : ℕ} {I J : Type}

variable {F G : I → Finset V} {X : Finset I} {Y : I → Finset V} {i : I}

structure Routes (E : V → V → Prop) (U : Finset V) (F G : I → Finset V)
    (X : Finset I) (Y : I → Finset V) : Prop where
  packet : ∀ ⦃i⦄, i ∈ X → Pack E U (F i) (G i) (Y i)
  sep : ∀ ⦃i⦄, i ∈ X → ∀ ⦃j⦄, j ∈ X → ∀ ⦃x⦄, x ∈ Y i → x ∈ Y j → i = j

theorem Routes.extend (r : Routes E (U \ S) F G X Y) (p : Pack E U (F i) (G i) S)
    (ni : i ∉ X) : ∃ Z, Routes E U F G (insert i X) Z := by
  let Z := Function.update Y i S
  have eq : Z i = S := Function.update_self ..
  have old {j} (hj : j ∈ X) : Z j = Y j := Function.update_of_ne (by rintro rfl;contradiction) ..
  have no {j x} (hj : j ∈ X) (hx : x ∈ Z j) (hs : x ∈ Z i) : False := by
    rw [old hj] at hx
    rw [eq] at hs
    exact (mem_sdiff.mp ((r.packet hj).inside hx)).2 hs
  refine ⟨Z,?_,?_⟩
  · intro j hj
    rcases mem_insert.mp hj with rfl|u
    · rw [eq];exact p
    rw [old u]
    exact { r.packet u with inside := (r.packet u).inside.trans sdiff_subset }
  · intro a ha b hb x hx hy
    rcases mem_insert.mp ha with rfl|l <;> rcases mem_insert.mp hb with rfl|k
    · rfl
    · exact (no k hy hx).elim
    · exact (no l hx hy).elim
    · rw [old l] at hx
      rw [old k] at hy
      exact r.sep l k hx hy

variable [Fintype V] [Fintype I]

theorem reroute (s : Sym E) (pos : 0 < m) (no : ¬ Nonempty (Crossing E m d))
    (q : ∀ i ∈ X, Linked E U (F i) (G i) (reserve I m d X.card)) :
    ∃ Y, Routes E U F G X Y := by
  induction X using Finset.induction_on generalizing U with
  | empty => exact ⟨fun _ => ∅,by constructor <;> simp⟩
  | @insert i X ni ih =>
    let k := reserve I m d X.card
    have all (j) (hj : j ∈ insert i X) :
        Linked E U (F j) (G j) (quota I m d (k+m)) := by
      have a := q j hj
      rw [card_insert_of_notMem ni,reserve] at a
      exact a
    obtain ⟨p⟩ := all i (mem_insert_self ..)
    have fewer (j) (hj : j ∈ X) : Linked E U (F j) (G j) (k+m) :=
      (all j (mem_insert_of_mem hj)).fewer (by unfold quota;omega)
    obtain ⟨j,hj⟩ := avoid s p.columns fewer pos (le_refl (k+m)) le_rfl no
    obtain ⟨Y,r⟩ := ih hj
    exact r.extend (p.ok j) ni

end TensorFrontier.Route
