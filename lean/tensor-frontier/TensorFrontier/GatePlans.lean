import TensorFrontier.GateTables
import TensorFrontier.OrderPlan

/-!
# Constructing symmetric circuits along a decomposition

For general and skew circuits the state can shrink to the boundary
before the next vertex is added. In a formula the entire ancestor
assignment is retained in the index to avoid sharing a gate.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Sym

open MvPolynomial
variable {n : ℕ} {F : Type} [Field F] {π ρ : Γ n}
  {m : Model} {k b : ℕ}
open Pattern
variable {P : Pattern} {A B W Y U : Finset P.V}
    {w d : ℕ} {x : P.V}

theorem extend_update (no : x ∉ B) (f : P.V → Fin n) (i : Fin n) (g : Val B n) :
    fill f (extend (x := x) i g) = Function.update (fill f g) x i := by
  rw [fill_extend no]
  funext v
  by_cases hv : v = x
  · simp [hv,fill,no]
  by_cases h : v ∈ B <;> simp [hv,h,fill]

theorem edge_ends (live : boundary (insert x U) ⊆ B) (e : P.E) (he : e ∈ newEdges x U) :
    P.Lend e ∈ insert x B ∧ P.Rend e ∈ insert x B := by
  obtain ⟨hit,old⟩ := mem_sdiff.mp he
  obtain ⟨l,r⟩ := ends_live hit
  have step (v : P.V) (hv : v ∈ insert x U ∪ boundary (insert x U)) (no : v ∉ U) :
      v ∈ insert x B := by
    rcases mem_union.mp hv with h|h
    · exact mem_insert.mpr (Or.inl ((mem_insert.mp h).resolve_right no))
    exact mem_insert_of_mem (live h)
  exact ⟨step _ l (fun h => old (touches.mpr (Or.inl h))),
    step _ r (fun h => old (touches.mpr (Or.inr h)))⟩

theorem Provides.insert {f : P.V → Fin n} (no : x ∉ U) (free : x ∉ B)
    (live : boundary (insert x U) ⊆ B) (bd : B.card < d)
    (h : Provides m (price n d) (keys n (insert x B)) (table F U (insert x B) f)) :
    Provides m (price n d) (keys n B) (table F (insert x U) B f) := by
  have cap := keys_bound n ((card_insert_le x B).trans bd)
  have edges := h.edges (f := f) cap (edge_ends live)
  have summ := edges.drop free (keys_bound n bd.le)
  convert summ using 1
  funext s
  rw [table,value_insert F no]
  refine sum_congr rfl ?_
  intro i _
  simp only [table,extend_update free]

structure Context (m : Model) (k d : ℕ) (U A : Finset P.V) : Prop where
  live : boundary U ⊆ A
  outer : Disjoint U A
  fits : A.card ≤ d
  formula : m = .formula → A.card + k ≤ d
  general : m ≠ .formula → k+1 ≤ d

theorem Context.shrink (c : Context m k d (insert x U) A)
    (no : x ∉ U) (pos : m = .formula → 0 < k)
    (width : m ≠ .formula → (boundary (insert x U)).card ≤ k) :
    ∃ B ⊆ A, (m = .formula → B = A) ∧ x ∉ B ∧
      boundary (insert x U) ⊆ B ∧ B.card < d ∧
      Context m (if m = .formula then k-1 else k) d U (insert x B) := by
  let B := if m = .formula then A else boundary (insert x U)
  have sub : B ⊆ A := by unfold B; split;exact Subset.rfl;exact c.live
  have same (e : m = .formula) : B = A := by simp [B,e]
  have live : boundary (insert x U) ⊆ B := by unfold B;split;exact c.live;exact Subset.rfl
  have fresh : x ∉ B := fun h => disjoint_left.mp c.outer (mem_insert_self ..) (sub h)
  have room : B.card < d := by
    by_cases eq : m = .formula
    · rw [same eq]
      have := c.formula eq
      have := pos eq
      omega
    rw [show B = boundary (insert x U) from ite_eq_right eq]
    exact (width eq).trans_lt (c.general eq)
  refine ⟨B,sub,same,fresh,live,room,?_,?_,(card_insert_le ..).trans room,?_,?_⟩
  · exact boundary_insert.trans (insert_subset_insert x live)
  · apply disjoint_left.mpr
    intro v hv hx
    rcases mem_insert.mp hx with rfl|h
    · exact no hv
    exact disjoint_left.mp c.outer (mem_insert_of_mem hv) (sub h)
  · intro e
    rw [ite_eq_left e,card_insert_of_notMem fresh,same e]
    have := c.formula e
    have := pos e
    omega
  · intro e;rw [ite_eq_right e];exact c.general e

theorem context_table (F : Type) [Field F] (f : P.V → Fin n)
    (h : P.Plan m k U) (c : Context m k d U W) :
    Provides m (price n d) (keys n W) (table F U W f) := by
  induction h generalizing W with
  | empty =>
    convert Provides.const m (keys_bound n c.fits) (1:F) using 1
    funext s
    simp [table]
  | @split A B k ok _ _ cut _ _ l r =>
    obtain ⟨a,b⟩ := disjoint_union_left.mp c.outer
    have u := l (W := W) ⟨cut.boundary_sub.trans c.live,a,c.fits,c.formula,c.general⟩
    have right : boundary B ⊆ W := by
      apply cut.symm.boundary_sub.trans
      rw [union_comm B A]
      exact c.live
    have v := r (W := W) ⟨right,b,c.fits,c.formula,c.general⟩
    convert u.mul v (keys_bound n c.fits) ok using 1
    funext s
    exact value_split F cut _
  | @remove x U k no pos bd _ ih =>
    obtain ⟨A,sub,same,fresh,live,room,smaller⟩ := c.shrink no pos bd
    have t := (ih smaller).insert no fresh live room
    exact t.restrict sub same live (keys_bound n c.fits)


end TensorFrontier.Hom.Sym
