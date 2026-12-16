import TensorFrontier.MatchingWitness
import TensorFrontier.ColoredWords

/-!
# A clique inside the injective polynomial

Diagonal pairs test equality of the two words. Strictly upper
triangular pairs supply one variable for each two-element color set.
All remaining entries are one. The target has full support.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj


open MvPolynomial Robust
variable {G : Pattern} {k q n m : ℕ} {F : Type} [Field F]

def two (i j : Fin k) (h : i < j) : Slot k 2 := ⟨{i,j},by simp [h.ne]⟩

def cliqueTable (F : Type) [Field F] : Table k q (Variable k 2 q) F :=
  fun i j => if h : i.1 < j.1 then
    X ⟨two i.1 j.1 h,fun a => if a.val = i.1 then i.2 else j.2⟩
  else if i.1 = j.1 ∧ i.2 ≠ j.2 then 0 else 1

theorem clique_degree (i j : Label k q) : (cliqueTable F i j).totalDegree ≤ 2 := by
  unfold cliqueTable
  split_ifs <;> simp

theorem disagree {a b : Word k q} (h : a ≠ b) : target (cliqueTable F) a b = 0 := by
  obtain ⟨i,e⟩ := Function.ne_iff.mp h
  exact prod_eq_zero (mem_univ (i,i)) (by simp [cliqueTable,e])

theorem diagonal (a : Word k q) :
    target (cliqueTable F) a a =
      ∏ h : Slot k 2, (X ⟨h,restrictTo a h⟩ : MvPolynomial (Variable k 2 q) F) := by
  let P : Finset (Pair k) := univ.filter fun p => p.1 < p.2
  have lt {p : Pair k} (hp : p ∈ P) : p.1 < p.2 := (mem_filter.mp hp).2
  unfold target
  rw [← prod_subset (subset_univ P) (fun p _ h => by
    have u : ¬ p.1 < p.2 := fun t => h (mem_filter.mpr ⟨mem_univ _,t⟩)
    simp [cliqueTable,u]
    exact congrArg a)]
  refine prod_bij (fun p hp => two p.1 p.2 (lt hp)) (fun _ _ => mem_univ _) ?_ ?_ ?_
  · rintro ⟨i,j⟩ hi ⟨u,v⟩ hu he
    have l : i < j := lt hi
    have r : u < v := lt hu
    have eq : ({i,j} : Finset (Fin k)) = {u,v} := congrArg Subtype.val he
    have t : i = u ∨ i = v := by
      simpa using (show i ∈ ({u,v} : Finset (Fin k)) by rw [← eq];simp)
    have s : j = u ∨ j = v := by
      simpa using (show j ∈ ({u,v} : Finset (Fin k)) by rw [← eq];simp)
    exact Prod.ext (by change i = u;omega) (by change j = v;omega)
  · rintro ⟨S,hS⟩ _
    obtain ⟨i,j,e,rfl⟩ := card_eq_two.mp hS
    rcases e.lt_or_gt with h|h
    · exact ⟨(i,j),mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
    · exact ⟨(j,i),mem_filter.mpr ⟨mem_univ _,h⟩,Subtype.ext (pair_comm _ _)⟩
  · intro p hp
    simp only [cliqueTable,dite_eq_left (lt hp)]
    refine congrArg X (congrArg (Sigma.mk _) ?_)
    funext i
    have h : i.val = p.1 ∨ i.val = p.2 := by simpa [two] using i.property
    rcases h with h|h
    · simp [restrictTo,h]
    · simp [restrictTo,h,(lt hp).ne']

variable [NeZero q]

def coefficients (G : Pattern) (F : Type) [Field F] (a : Word k q) : F := mass G a a

theorem selected_clique (G : Pattern) :
    filtered G (cliqueTable (k := k) (q := q) F) =
      Robust.polynomial 2 (coefficients (k := k) (q := q) G F) := by
  rw [positive_sum,Robust.polynomial]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single a,diagonal]
  · rfl
  · exact fun b _ e => by rw [disagree (Ne.symm e),mul_zero]
  · simp

/-- The matching produces a full-support weighted transversal polynomial. -/
theorem matching_project [CharZero F] (h : Matching G (Sq k))
    (u : G.l + Sq k * Fintype.card (Label k q) ≤ n)
    (v : G.r + Sq k * Fintype.card (Label k q) ≤ m) {c : F} (hc : c ≠ 0) :
    ∃ w : Word k q → F, (∀ x, w x ≠ 0) ∧
      Quadratic (overhead G k) (C c * poly G F n m) (Robust.polynomial 2 w) := by
  refine ⟨coefficients G F,fun x => ?_,?_⟩
  · exact Nat.cast_ne_zero.mpr (mass_pos h x x).ne'
  · rw [← selected_clique]
    exact (filter_project G _ clique_degree h.bounds.1 h.bounds.2 u v).scale_source hc


end TensorFrontier.Hom.Inj
