import TensorFrontier.ProfileTuples

/-! # Recording matched tuples and retaining all previously assigned coordinates -/
noncomputable section
open Finset Function
open scoped Classical BigOperators
namespace TensorFrontier.Counting.Play
variable {I A : Type} {d n m : ℕ} {X Y : Table n m} {S : Finset (Fin d)}
  {e f : Env d n m} {v : A → Point n m}

theorem unused (h : S.card < d) : ∃ i, i ∉ S := by
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card
    (show S.card < (univ : Finset (Fin d)).card by simpa using h)
  exact ⟨i,hi⟩

theorem Replies.tuples [Fintype A] (r : Replies d X Y v)
    (I : Type) [Fintype I] {S : Finset (Fin d)} {e f : Env d n m} (a : Same S X Y e f) (size : S.card + Fintype.card I ≤ d) :
    ∃ u : Equiv.Perm (I → A), ∀ x, ∃ T e' f',
      Same T X Y e' f' ∧ T.card ≤ S.card + Fintype.card I ∧
      Extends S e f T e' f' ∧ Records T e' f' v x (u x) := by
  cases isEmpty_or_nonempty I with
  | inl empty =>
    refine ⟨Equiv.refl _,fun x => ⟨S,e,f,a,Nat.le_add_right ..,?_,?_⟩⟩
    · exact fun j hj => ⟨hj,rfl,rfl⟩
    · exact fun i => isEmptyElim i
  | inr live =>
    let i := live.some
    have pos := Fintype.card_pos (α := I)
    have card : Fintype.card (Tail i) + 1 = Fintype.card I := by
      have c := Fintype.card_subtype_compl (fun j => j = i)
      have e : Fintype.card {j // j = i} = 1 := by simp
      change Fintype.card (Tail i) = _ at c
      omega
    obtain ⟨j,hj⟩ := unused (by omega : S.card < d)
    have step := card_insert_of_notMem hj
    obtain ⟨p,hp⟩ := r _ _ _ a j
    choose q hq using fun b => Replies.tuples r (Tail i) (hp b) (by omega)
    obtain ⟨u,hu⟩ := triangular i p q
    refine ⟨u,fun x => ?_⟩
    obtain ⟨T,g,h,k,w,t,s⟩ := hq (x i) (tail i x)
    refine ⟨T,g,h,k,by omega,(later j hj _ _).trans t,?_⟩
    intro l
    by_cases z : l = i
    · subst l
      obtain ⟨mem,c,b⟩ := t j (mem_insert_self ..)
      exact ⟨j,mem,by simpa using c,by rw [(hu x).1];simpa using b⟩
    · rw [← (hu x).2] at s
      exact s ⟨l,z⟩
termination_by Fintype.card I
decreasing_by
  all_goals simp_wf
  all_goals omega

theorem Same.equal (h : Same S X Y e f) {i j : Fin d} (a : i ∈ S) (b : j ∈ S) :
    e i = e j ↔ f i = f j :=
  h.test (.same i j) (insert_subset a (singleton_subset_iff.mpr b))

theorem Same.value (h : Same S X Y e f) {i j : Fin d} (a : i ∈ S) (b : j ∈ S)
    {u u' : Fin n} {v v' : Fin m} (l : e i = some (.inl u)) (r : e j = some (.inr v))
    (l' : f i = some (.inl u')) (r' : f j = some (.inr v')) :
    X u v = Y u' v' := by
  have t := h.test (.edge i j (X u v)) (insert_subset a (singleton_subset_iff.mpr b))
  simpa [Formula.eval,l,r,l',r',weighted,eq_comm] using t

end TensorFrontier.Counting.Play
