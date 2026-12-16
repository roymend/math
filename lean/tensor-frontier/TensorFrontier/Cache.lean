import TensorFrontier.TreeCost

/-!
# Storing a table once and reusing its entries

The index of the table records only outside vertices adjacent to the
piece. The continuation in `Cached` may use any entry any number of
times, without being charged for another copy.
-/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom
namespace Pattern
variable {P : Pattern}

variable {A B U W : Finset P.V} {k : ℕ} {x y v : P.V} {m : Model}

open MvPolynomial
variable {n : ℕ} (K : Type) [Field K]

abbrev known (n : ℕ) (U : Finset P.V) : Set (RingOf n K) := Set.range (value K U)

def Cached (m : Model) (n : ℕ) (U : Finset P.V) (s : ℕ) :=
  ∀ (H : Set (RingOf n K)) (t : ℕ) (p : RingOf n K),
    Build m (H ∪ known K n U) t p → Build m H (s+t) p

def tableCost (n d k : ℕ) := n^(k+1) * ((n+1)*(d+1))

theorem table {s t : ℕ} (ok : m ≠ .formula) (hn : 0 < n)
    (width : (boundary U).card ≤ k+1) (cost : s ≤ (n+1)*(P.deg+1))
    {H : Set (RingOf n K)} {p : RingOf n K}
    (entry : ∀ f, Build m H s (value K U f))
    (later : Build m (H ∪ known K n U) t p) :
    Build m H (tableCost n P.deg k + t) p := by
  let Y : Val (boundary U) n → RingOf n K :=
    fun u => value K U (fill (fun _ => ⟨0,hn⟩) u)
  have sub : known K n U ⊆ Set.range Y := by
    rintro _ ⟨f,rfl⟩
    refine ⟨fun v => f v.1,value_congr K ?_⟩
    exact fun _ hv => fill_in _ _ hv
  have a := Build.all ok Y (fun _ => entry _) (later.mono (Set.union_subset_union_right _ sub))
  have le : Fintype.card (Val (boundary U) n) ≤ n^(k+1) := by
    simp only [Val,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
    exact Nat.pow_le_pow_right hn width
  exact a.relax (Nat.add_le_add_right (Nat.mul_le_mul le cost) _)

theorem cached_empty (ok : m ≠ .formula) :
    Cached K m n (∅ : Finset P.V) 0 := by
  intro H t p h
  apply Build.share ok (Build.unit H)
  apply h.mono
  rintro v (hv | ⟨f,rfl⟩)
  · exact Set.mem_insert_of_mem _ hv
  · simp

theorem store (ok : m ≠ .formula) (hn : 0 < n) (h : P.Plan m k U)
    (width : (boundary U).card ≤ k+1) :
    Cached K m n U (nodes U * tableCost n P.deg k) := by
  induction h with
  | empty =>
    simpa [nodes] using cached_empty (P := P) (n := n) K ok
  | @split A B k fine ha hb cut _ _ i j =>
    have l := i ((card_le_card cut.boundary_sub).trans width)
    have r := j ((card_le_card cut.symm.boundary_sub).trans (by rwa [union_comm]))
    intro H t p later
    rw [← nodes_split ha hb cut,add_mul,one_mul,add_mul,add_assoc,add_assoc]
    apply l
    apply r
    apply table K ok hn width (s := 1) (by
      exact Nat.succ_le_of_lt (by positivity))
    · apply compute_parts (s := 0) (t := 0) fine cut
      · exact fun f => Build.given (Or.inl (Or.inr ⟨f,rfl⟩))
      · exact fun f => Build.given (Or.inr ⟨f,rfl⟩)
    · apply later.mono
      exact Set.union_subset_union_left _ (Set.subset_union_left.trans Set.subset_union_left)
  | @remove x A k no _ bd _ i =>
    rw [ite_eq_right ok] at i
    have small : (boundary A).card ≤ k+1 :=
      ((card_le_card (boundary_insert (x := x))).trans (card_insert_le ..)).trans
        (Nat.succ_le_succ (bd ok))
    intro H t p later
    apply Build.relax _ (Nat.add_le_add_right
      (Nat.mul_le_mul_right (tableCost n P.deg k) (nodes_insert no)) _)
    rw [add_mul,one_mul,add_assoc]
    apply i small
    apply table K ok hn width (s := n*(0+P.deg+1))
    · rw [zero_add]
      exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    · apply compute_root x A no
      exact fun f => Build.given (Or.inr ⟨f,rfl⟩)
    · exact later.mono (Set.union_subset_union_left _ Set.subset_union_left)

end Pattern
end TensorFrontier.Hom
