import TensorFrontier.Reynolds

/-!
# Eliminating one free name at a time

Averaging over transpositions with all available names is enough.
The large-group average is unchanged. The new expression is a single
unrestricted sum minus the substitutions hitting already named indices.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Sym

open MvPolynomial
variable {n : ℕ} {F : Type} [Field F] {π ρ : Γ n}
  {S T U : Finset (Name n)} {m : Model} {k b : ℕ}
variable {i j : Name n} {f g : Term F n} {p q : R F n}

def usedValues (S : Finset (Name n)) (i : Name n) :=
  univ.filter (fun z => (i.1,z) ∈ S)

def available (S : Finset (Name n)) (i : Name n) :=
  (univ : Finset (Fin n)) \ usedValues S i

theorem available_mem {z : Fin n} : z ∈ available S i ↔ (i.1,z) ∉ S := by
  simp [available,usedValues]

def forget (S : Finset (Name n)) (i : Name n) (p : R F n) : R F n :=
  C ((available S i).card : F)⁻¹ *
    ∑ z ∈ available S i, (moves F n).move (switch i (i.1,z)) p

theorem Expr.at_fresh (h : Expr m k (insert i S) f) (hi : i ∉ S)
    (z : Fin n) (hz : z ∈ available S i) :
    (moves F n).move (switch i (i.1,z)) (f (init n)) =
      f (Function.update (init n) i z) := by
  rw [← h.equivariant]
  apply h.local_eq
  intro j hj
  rcases mem_insert.mp hj with rfl|ha
  · rw [Function.update_self]
    exact congrArg (fun a : Name n => a.2) (switch_at (i := j) (j := (j.1,z)) rfl)
  rw [Function.update_of_ne (ne_of_mem_of_not_mem ha hi)]
  exact congrArg (fun a : Name n => a.2)
    (switch_fixes (i := i) (j := (i.1,z)) rfl hi (available_mem.mp hz) j ha)

theorem Expr.at_used (h : Expr m k (insert i S) f) (z : Fin n) (hz : z ∈ usedValues S i) :
    Described m k S (f (Function.update (init n) i z)) := by
  let e := Function.update (id : Name n → Name n) i (i.1,z)
  have side (j : Name n) : (e j).1 = j.1 := by
    by_cases eq : j = i <;> simp [e,eq]
  have live (j) (hj : j ∈ insert i S) : e j ∈ S := by
    by_cases eq : j = i
    · simp [e,eq,(mem_filter.mp hz).2]
    simpa [e,eq] using (mem_insert.mp hj).resolve_left eq
  refine ⟨_,.change e side live h,?_⟩
  apply congrArg f
  funext j
  by_cases eq : j = i <;> simp [e,init,eq]

theorem Described.forget (hi : i ∉ S)
    (pos : m = .formula → 0 < k) (bd : m ≠ .formula → S.card ≤ k)
    (h : Described m (if m = .formula then k-1 else k) (insert i S) p) :
    Described m k S (forget S i p) := by
  obtain ⟨f,h,rfl⟩ := h
  have all : Described m k S (collect i f (init n)) := ⟨_,.bind hi pos bd h,rfl⟩
  have less : Described m k S (∑ z ∈ usedValues S i, f (Function.update (init n) i z)) :=
    sum _ _ (fun z hz => (h.at_used z hz).extend (by split <;> omega) Subset.rfl)
  have sub := all.sub less
  unfold collect at sub
  rw [← sum_sdiff (subset_univ (usedValues S i)),add_sub_cancel_right] at sub
  unfold Sym.forget
  rw [sum_congr rfl (h.at_fresh hi)]
  exact sub.scale _

variable [CharZero F]

theorem avg_forget (sub : S ⊆ T) (hi : i ∉ T) (p : R F n) :
    avg S (forget T i p) = avg S p := by
  rw [forget,avg_C,avg_sum]
  apply average_same
  · exact ⟨i.2,available_mem.mpr hi⟩
  · intro z hz
    exact avg_shift ((switch_fixes (i := i) (j := (i.1,z)) rfl hi (available_mem.mp hz)).sub sub) p

def budgetAt (m : Model) (k : ℕ) (S : Finset (Name n)) :=
  if m = .formula then k-S.card else k

def Scoped (m : Model) (k : ℕ) (S : Finset (Name n)) (p : R F n) :=
  Described m (budgetAt m k S) S p

theorem Scoped.average (sub : S ⊆ U) (bd : U.card ≤ k) (h : Scoped m k U p) :
    Scoped m k S (avg S p) := by
  induction U using Finset.strongInductionOn generalizing p with
  | _ U ih =>
    by_cases le : U ⊆ S
    · have eq := Subset.antisymm sub le
      subst U
      rw [avg_fixed (Described.supports h)]
      exact h
    obtain ⟨i,hi,no⟩ := not_subset.mp le
    let T := U.erase i
    have ss : S ⊆ T := by
      intro j hj
      exact mem_erase.mpr ⟨ne_of_mem_of_not_mem hj no,sub hj⟩
    have lt : T.card < U.card := card_erase_lt_of_mem hi
    have fresh : i ∉ T := notMem_erase _ _
    rw [← avg_forget ss fresh]
    apply ih T (erase_ssubset hi) ss (by omega)
    apply Described.forget fresh
    · intro e
      simp only [budgetAt,e,ite_true]
      omega
    · intro e
      simp only [budgetAt,e,ite_false]
      omega
    have back : insert i T = U := insert_erase hi
    rw [back]
    have eq : (if m = .formula then budgetAt m k T - 1 else budgetAt m k T) =
        budgetAt m k U := by
      have size : T.card + 1 = U.card := (card_insert_of_notMem fresh).symm.trans
        (congrArg card back)
      unfold budgetAt
      split <;> omega
    rw [eq]
    exact h


end TensorFrontier.Hom.Sym
