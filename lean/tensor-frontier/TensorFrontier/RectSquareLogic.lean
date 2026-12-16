import TensorFrontier.RectSquare

/-! # Transporting counting formulas through square enlargement -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Rectangular

namespace Square
open Counting Counting.Play Function
variable {n m d : ℕ} {S : Finset (Fin d)} {X Y : Table n m}
  {e f : Env d n m} {i j : Fin d}

theorem compare (p : Formula d) (h : Same S X Y e f) (t : Filled S e f)
    (b : Fin d → Bool) (a : p.free ⊆ S) :
    p.eval (square X) (copy e b) ↔ p.eval (square Y) (copy f b) := by
  induction p generalizing S e f b with
  | top => rfl
  | left i =>
    obtain ⟨u,v,c,g⟩ := t i (a (mem_singleton_self _))
    cases w : b i <;> simp [Formula.eval,copy,c,g,w,put]
  | right i =>
    obtain ⟨u,v,c,g⟩ := t i (a (mem_singleton_self _))
    cases w : b i <;> simp [Formula.eval,copy,c,g,w,put]
  | same i j =>
    have l := a (mem_insert_self ..)
    have r := a (mem_insert_of_mem (mem_singleton_self j))
    obtain ⟨u,x,c,g⟩ := t i l
    obtain ⟨v,y,w,z⟩ := t j r
    have eq : u = v ↔ x = y := by simpa [c,g,w,z] using h.equal l r
    simp [Formula.eval,copy,c,w,g,z,put_eq,eq]
  | edge i j q =>
    have l := a (mem_insert_self ..)
    have r := a (mem_insert_of_mem (mem_singleton_self j))
    obtain ⟨u,x,c,g⟩ := t i l
    obtain ⟨v,y,w,z⟩ := t j r
    have eq := edge h l r c w g z
    cases s : b i <;> cases k : b j <;>
      simp [Formula.eval,copy,c,w,g,z,s,k,put,weighted,square,eq]
  | neg _ ih => exact not_congr (ih h t b a)
  | and _ _ ih jh =>
    exact and_congr (ih h t b (subset_trans subset_union_left a))
      (jh h t b (subset_trans subset_union_right a))
  | count i k p ih =>
    have room : p.free ⊆ insert i S := by
      intro j hj
      by_cases u : j = i
      · exact mem_insert.mpr (.inl u)
      exact mem_insert_of_mem (a (mem_erase.mpr ⟨u,hj⟩))
    obtain ⟨π,c⟩ := respond h i
    let count (U : Table n m) (w : Env d n m) (s : Bool) :=
      ∑ j : Fin (n+m), if p.eval (square U) (update (copy w b) i
        (some (if s then .inr j else .inl j))) then 1 else 0
    have eq (s : Bool) : count X e s = count Y f s := by
      unfold count
      rw [← Equiv.sum_comp (finSumFinEquiv (m := n) (n := m)),
        ← Equiv.sum_comp (finSumFinEquiv (m := n) (n := m))
          (fun j => if p.eval (square Y) (update (copy f b) i
            (some (if s then .inr j else .inl j))) then 1 else 0)]
      refine Fintype.sum_equiv π _ _ fun x => ?_
      have w := ih (c x) (filled_update t i x (π x)) (update b i s) room
      rw [copy_update,copy_update] at w
      exact if_congr w rfl rfl
    exact iff_of_eq (congrArg (· = k) (congrArg₂ (· + ·) (eq false) (eq true)))

theorem preserve (h : Indist d X Y) : Indist d (square X) (square Y) := by
  intro p hp
  exact compare p (initial h) (by intro i hi;simp at hi)
    (fun _ => false) (by rw [hp])

end Square

end TensorFrontier.Hom.Rectangular
