import TensorFrontier.Arithmetic
import TensorFrontier.Touch

/-!
# Treewidth, pathwidth and treedepth

Forget the bipartition for decompositions. Repeated edges impose the
same bag condition as a single edge. Treedepth is defined recursively
by disjoint union and adjoining a root. The intermediate predicate
`Plan` also records how to evaluate the polynomial.
-/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom
namespace Pattern
variable {P : Pattern}

variable {A B U W : Finset P.V} {k : ℕ} {x y v : P.V} {m : Model}

def graph (P : Pattern) : IncidenceGraph where
  V := P.V
  E := P.E
  left := P.Lend
  right := P.Rend
  loopless := by intro i; simp [Lend,Rend]

def boundary (U : Finset P.V) :=
  univ.filter (fun x => x ∉ U ∧ ∃ y ∈ U, P.Adj x y)

theorem boundary_iff : x ∈ boundary U ↔ x ∉ U ∧ ∃ y ∈ U, P.Adj x y := by
  simp [boundary]

def Apart (A B : Finset P.V) :=
  Disjoint A B ∧ ∀ x ∈ A, ∀ y ∈ B, ¬P.Adj x y

theorem Apart.symm (h : Apart A B) : Apart B A :=
  ⟨h.1.symm,fun _ hy _ hx a => h.2 _ hx _ hy a.symm⟩

theorem Apart.boundary_sub (h : Apart A B) : boundary A ⊆ boundary (A ∪ B) := by
  intro v hv
  obtain ⟨no,x,hx,adj⟩ := boundary_iff.mp hv
  exact boundary_iff.mpr ⟨fun e => h.2 _ hx _ ((mem_union.mp e).resolve_left no) adj.symm,
    x,mem_union_left _ hx,adj⟩

theorem boundary_insert : boundary A ⊆ insert x (boundary (insert x A)) := by
  intro v hv
  obtain ⟨no,y,hy,adj⟩ := boundary_iff.mp hv
  by_cases e : v = x
  · exact mem_insert.mpr (Or.inl e)
  · exact mem_insert_of_mem (boundary_iff.mpr ⟨by simp [no,e],y,mem_insert_of_mem hy,adj⟩)

inductive Plan (P : Pattern) (m : Model) : ℕ → Finset P.V → Prop
  | empty (k : ℕ) : Plan P m k ∅
  | split {A B : Finset P.V} {k : ℕ} : m ≠ .abp → A.Nonempty → B.Nonempty → Apart A B →
      Plan P m k A → Plan P m k B → Plan P m k (A ∪ B)
  | remove {x : P.V} {A : Finset P.V} {k : ℕ} : x ∉ A →
      (m = .formula → 0 < k) → (m ≠ .formula → (boundary (insert x A)).card ≤ k) →
      Plan P m (if m = .formula then k-1 else k) A → Plan P m k (insert x A)

abbrev Bags (P : Pattern) := P.graph.TreeDecomposition

def Above (D : P.Bags) (a b : D.Bag) := ∃ i : ℕ, D.parent^[i] b = a

def Linear (D : P.Bags) := ∀ a b, Above D a b ∨ Above D b a

def Width (P : Pattern) (m : Model) (k : ℕ) : Prop :=
  match m with
  | .circuit => P.graph.TreewidthAtMost k
  | .abp => ∃ D : P.Bags, Linear D ∧ ∀ i, (D.bag i).card ≤ k+1
  | .formula => P.Plan .formula k univ

theorem Plan.larger (h : P.Plan m k A) {l} (le : k ≤ l) : P.Plan m l A := by
  induction h generalizing l with
  | empty => exact .empty _
  | split ok a b cut _ _ i j => exact .split ok a b cut (i le) (j le)
  | remove no pos bd _ i =>
    exact .remove no (fun e => (pos e).trans_le le) (fun e => (bd e).trans le)
      (i (by split <;> omega))

theorem Width.larger (h : P.Width m k) {l} (le : k ≤ l) : P.Width m l := by
  cases m with
  | formula => exact Plan.larger h le
  | abp =>
    obtain ⟨D,lin,b⟩ := h
    exact ⟨D,lin,fun i => (b i).trans (Nat.succ_le_succ le)⟩
  | circuit =>
    obtain ⟨D,b⟩ := h
    exact ⟨D,fun i => (b i).trans (Nat.succ_le_succ le)⟩

theorem depth_card (U : Finset P.V) : P.Plan .formula U.card U := by
  induction U using Finset.induction_on with
  | empty => exact .empty _
  | @insert v U no ih =>
    rw [card_insert_of_notMem no]
    exact .remove no (by simp) (by simp) (by simpa using ih)

def whole (P : Pattern) : P.Bags where
  Bag := Unit
  root := ()
  parent _ := ()
  level _ := 0
  parent_root := rfl
  parent_lt := by simp
  bag _ := univ
  vertex_cover _ := ⟨(),mem_univ _⟩
  edge_cover _ := ⟨(),mem_univ _,mem_univ _⟩
  running _ := ⟨(),mem_univ _,fun i _ => ⟨0,by cases i; rfl,by simp⟩⟩

theorem trivialWidth (P : Pattern) (m : Model) : P.Width m (Fintype.card P.V) := by
  have b (i) : (P.whole.bag i).card ≤ Fintype.card P.V + 1 := by
    change (univ : Finset P.V).card ≤ _
    simp
  cases m with
  | formula => simpa [Width] using depth_card (P := P) univ
  | abp => exact ⟨P.whole,fun a b => Or.inl ⟨0,Subsingleton.elim (α := Unit) _ _⟩,b⟩
  | circuit => exact ⟨P.whole,b⟩

end Pattern
end TensorFrontier.Hom
