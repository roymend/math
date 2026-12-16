import TensorFrontier.Live

/-!
# Sharp excluded-forest theorem

The spanning construction is from Seymour (arXiv:2309.05100,
Theorem 1.3). It works here for arbitrary oriented forests, so
components need not be joined by auxiliary edges.
-/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom
open Pattern Route
namespace Sweep
variable {P : Pattern} {w k : ℕ} {x y z : P.V}
open Border
variable {a b c d : Border P}
variable {V : Type} {E : V → V → Prop} {H : V → Finset P.V} {S : Finset V} {v : V}

structure Rooted (E : V → V → Prop) where
  level : V → ℕ
  lt : ∀ ⦃i j⦄, E i j → level i < level j
  unique : ∀ ⦃i j k⦄, E i k → E j k → i = j

theorem new_vertex (h : Live a E S H) (m : Maximal w a) (bad : ¬ P.Width .abp w)
    (tree : Rooted E) (v : V) :
    ∃ z, z ∉ a.seen ∧ ∀ i ∈ S, E i v → ∃ x ∈ H i, P.Adj x z := by
  by_cases pre : ∃ i ∈ S, E i v
  · obtain ⟨i,hi,e⟩ := pre
    obtain ⟨x,hx,xf⟩ := h.hit i hi
    obtain ⟨z,nz,t⟩ := m.next xf
    exact ⟨z,nz,fun j _ r => tree.unique e r ▸ ⟨x,hx,t⟩⟩
  have ne : a.seen ≠ univ := fun he => bad (m.good.width he)
  have missing : ∃ z, z ∉ a.seen := by
    by_contra! all
    exact ne (eq_univ_of_forall all)
  obtain ⟨z,hz⟩ := missing
  exact ⟨z,hz,fun i hi e => (pre ⟨i,hi,e⟩).elim⟩

def Span (P : Pattern) (w : ℕ) (E : V → V → Prop) (S : Finset V) :=
  ∃ (a : Border P) (H : V → Finset P.V), Live a E S H ∧
    a.size = S.card ∧ (S.card ≤ w+1 → Maximal w a)

theorem grow (tree : Rooted E) (bad : ¬ P.Width .abp w)
    (s : Span P w E S) (nv : v ∉ S) (small : S.card ≤ w+1)
    (endpt : ∀ i ∈ insert v S, ¬ E v i) : Span P w E (insert v S) := by
  obtain ⟨a,H,h,ha,m⟩ := s
  have am := m small
  obtain ⟨z,nz,adj⟩ := new_vertex h am bad tree v
  obtain ⟨K,k⟩ := h.attach nv nz endpt adj
  have eq : (add a z).size = (insert v S).card := by rw [add_size nz,ha,card_insert_of_notMem nv]
  by_cases le : (insert v S).card ≤ w+1
  · rw [card_insert_of_notMem nv] at le
    obtain ⟨b,l,mb,hb,p⟩ := am.advance nz (by omega)
    obtain ⟨L,hl⟩ := k.push l p
    exact ⟨b,L,hl,hb.trans eq,fun _ => mb⟩
  exact ⟨_,K,k,eq,fun u => (le u).elim⟩

theorem spanning (tree : Rooted E) (bad : ¬ P.Width .abp w)
    (small : S.card ≤ w+2) : Span P w E S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases eq_empty_or_nonempty S with rfl|ne
    · obtain ⟨a,_,sz,ma⟩ := (Good.start (P := P) (w := w)).maximal
      exact ⟨a,fun _ => ∅,by constructor <;> simp, Nat.eq_zero_of_le_zero sz,fun _ => ma⟩
    obtain ⟨v,hv,top⟩ := S.exists_max_image tree.level ne
    have c : (S.erase v).card ≤ w+1 := by rw [card_erase_of_mem hv]; omega
    have span := ih _ (erase_ssubset hv) (by omega)
    rw [← insert_erase hv]
    apply grow tree bad span (notMem_erase v S) c
    rw [insert_erase hv]
    exact fun i h e => (top i h).not_gt (tree.lt e)

/-- A pattern of pathwidth greater than w contains every rooted
forest with at most w+2 vertices as a minor. -/
theorem excluded [Fintype V] (tree : Rooted E) (bad : ¬ P.Width .abp w)
    (small : Fintype.card V ≤ w+2) : Nonempty (Minor P E) := by
  obtain ⟨_,_,m,_⟩ := spanning tree bad (S := univ) (by simpa)
  exact m.model

open IncidenceGraph BinaryTree

def complete_forest (j L : ℕ) :
    Rooted (copies L (edgeRel (BinaryTree.graph j))) where
  level u := level j u.2
  lt := by
    rintro ⟨i,u⟩ ⟨k,v⟩ ⟨_,e,rfl,rfl⟩
    change level j (left j e) < level j (right j e)
    have L (t : BinaryTree.E j) : level j (left j t) < level j (right j t) := by
      simpa only [parent_right] using parent_lt j (right j t) (right_ne_root _ _)
    exact L e
  unique := by
    rintro ⟨i,u⟩ ⟨k,v⟩ ⟨l,s⟩ ⟨h,e,hu,he⟩ ⟨r,f,hv,hf⟩
    have eq := right_injective j (he.trans hf.symm)
    subst f
    exact Prod.ext (h.trans r.symm) (hu.symm.trans hv)

end Sweep

theorem forest_theorem : ForestTheorem := by
  intro j _ L _
  exact ⟨Fintype.card (Fin L × (BinaryTree.graph j).V) - 2,
    fun _ h => Sweep.excluded (Sweep.complete_forest j L) h (by omega)⟩

end TensorFrontier.Hom
