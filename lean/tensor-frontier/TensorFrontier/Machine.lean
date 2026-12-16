import TensorFrontier.Build

/-! # Running constructions in models that can retain earlier values -/
noncomputable section
open OAI OAI.Hierarchy OAI.Computability.VPVNP
open Finset MvPolynomial
open scoped Classical BigOperators
namespace TensorFrontier
namespace Build
variable {F σ : Type} [Field F] {m : Model} {A B : Set (MvPolynomial σ F)}
  {p q : MvPolynomial σ F} {s t : ℕ}

structure Machine (F σ : Type) [Field F] (m : Model) where
  Holds : Set (MvPolynomial σ F) → ℕ → Prop
  start : Holds ∅ 2
  mono : ∀ {A B n k}, Holds A n → B ⊆ A → n ≤ k → Holds B k
  one : ∀ {A n}, Holds A n → Holds (insert 1 A) n
  zero : ∀ {A n}, Holds A n → Holds (insert 0 A) n
  plus : ∀ {A n p q}, Holds A n → p ∈ A → q ∈ A → Holds (insert (p+q) A) (n+3)
  minus : ∀ {A n p q}, Holds A n → p ∈ A → q ∈ A → Holds (insert (p-q) A) (n+3)
  times : ∀ {A n p q}, m ≠ .abp → Holds A n → p ∈ A → q ∈ A → Holds (insert (p*q) A) (n+3)
  scale : ∀ {A n p} (c : F), Holds A n → p ∈ A → Holds (insert (p*C c) A) (n+3)
  var : ∀ {A n p} (x : σ), Holds A n → p ∈ A → Holds (insert (p*X x) A) (n+3)

variable (M : Machine F σ m)

def Runs (A : Set (MvPolynomial σ F)) (s : ℕ) (p : MvPolynomial σ F) :=
  ∀ {B n}, A ⊆ B → M.Holds B n → M.Holds (insert p B) (n+3*s)

theorem two (f : Runs M A s p) (g : Runs M A t q)
    {r : MvPolynomial σ F} (step : ∀ {B n}, M.Holds B n → p ∈ B → q ∈ B →
      M.Holds (insert r B) (n+3)) :
    Runs M A (s+t+1) r := by
  intro B n ab hb
  have h := g (ab.trans (Set.subset_insert ..)) (f ab hb)
  apply M.mono (step h (Set.mem_insert_of_mem _ (Set.mem_insert ..)) (Set.mem_insert ..))
  · exact Set.insert_subset_insert ((Set.subset_insert ..).trans (Set.subset_insert ..))
  · omega

theorem run (h : Build m A s p) : Runs M A s p := by
  induction h with
  | given hp =>
    intro B n ab hb
    exact M.mono hb (Set.insert_subset (ab hp) Set.Subset.rfl) (by omega)
  | unit => intro B n _ hb; simpa using M.one hb
  | nil => intro B n _ hb; simpa using M.zero hb
  | add _ _ i j => exact two M i j M.plus
  | sub _ _ i j => exact two M i j M.minus
  | mul ok _ _ i j => exact two M i j (M.times ok)
  | scale c _ i =>
    intro B n ab hb
    exact M.mono (M.scale c (i ab hb) (Set.mem_insert ..))
      (Set.insert_subset_insert (Set.subset_insert ..)) (by omega)
  | var x _ i =>
    intro B n ab hb
    exact M.mono (M.var x (i ab hb) (Set.mem_insert ..))
      (Set.insert_subset_insert (Set.subset_insert ..)) (by omega)
  | share _ _ _ i j =>
    intro B n ab hb
    exact M.mono (j (Set.insert_subset_insert ab) (i ab hb))
      (Set.insert_subset_insert (Set.subset_insert ..)) (by omega)
  | relax _ le i =>
    intro B n ab hb
    exact M.mono (i ab hb) Set.Subset.rfl (by omega)

theorem finish (h : Build m ∅ s p) : M.Holds {p} (2+3*s) :=
  by simpa using run M h Set.Subset.rfl M.start

end Build
end TensorFrontier
