import TensorFrontier.Critical

/-! # How the rows of a linkage meet a critical cut -/
noncomputable section
open Finset
open scoped Classical
namespace TensorFrontier.Route
variable {V : Type} {E D : V → V → Prop} {U A B S T L R : Finset V}
  {x y z : V} {k n : ℕ}
variable {h d r m N : ℕ} {I J : Type}

namespace Track
variable (q : Track E U A B) (c : Cut D U A B)

theorem left_on {a b} (l : a ≤ b) (u : b ≤ q.len) (ha : q.node a ∈ c.left)
    (clear : ∀ t, a ≤ t → t ≤ b → q.node t ∉ c.wall)
    (edges : ∀ t, a ≤ t → t < b → D (q.node t) (q.node (t+1))) :
    q.node b ∈ c.left := by
  induction b, l using Nat.le_induction with
  | base => exact ha
  | succ b l ih =>
    have k : q.node b ∈ c.left := ih (by omega)
      (fun t h v => clear t h (by omega)) (fun t h v => edges t h (by omega))
    exact (c.cases_at (q.mem _ u)).resolve_right
      (fun t => t.elim (fun e => c.no k e (edges b l (by omega))) (clear _ (by omega) le_rfl))

theorem prefix_left {b} (u : b ≤ q.len)
    (clear : ∀ t ≤ b, q.node t ∉ c.wall)
    (edges : ∀ t < b, D (q.node t) (q.node (t+1))) : q.node b ∈ c.left := by
  have ha := (c.cases_at (q.mem 0 (Nat.zero_le _))).resolve_right
    fun t => t.elim (c.src q.start) (clear _ (Nat.zero_le _))
  exact q.left_on c (Nat.zero_le _) u ha (fun t _ => clear t) (fun t _ => edges t)

theorem suffix_right {a} (u : a ≤ q.len)
    (clear : ∀ t, a ≤ t → t ≤ q.len → q.node t ∉ c.wall)
    (edges : ∀ t, a ≤ t → t < q.len → D (q.node t) (q.node (t+1))) : q.node a ∈ c.right := by
  have j := c.cases_at (q.mem a u)
  exact (j.resolve_left (fun l => c.dst q.finish
    (q.left_on c u le_rfl l clear edges))).resolve_right (clear a le_rfl u)

theorem must_hit (edges : ∀ t < q.len, D (q.node t) (q.node (t+1))) : q.Hit c.wall := by
  by_contra no
  exact c.dst q.finish (q.prefix_left c le_rfl (fun t ht h => no ⟨t,ht,h⟩) edges)

end Track

namespace Rails
variable (g : Rails E U A B h) {p i : Fin h} {a b t : ℕ}

def minus (p : Fin h) (t : ℕ) :=
  clip E ((g.row p).node t) ((g.row p).node (t+1))

theorem keep (ht : t < (g.row p).len) (ha : a < (g.row i).len) (ne : i ≠ p ∨ a ≠ t) :
    g.minus p t ((g.row i).node a) ((g.row i).node (a+1)) := by
  refine ⟨(g.row i).step _ ha,?_⟩
  rintro (⟨e,_⟩|⟨e,u⟩)
  · have ip := g.sep _ ha.le _ ht.le e
    subst i
    exact (ne.resolve_left (not_not.mpr rfl)) ((g.row _).simple _ ha.le _ ht.le e)
  · have ip := g.sep _ ha.le _ ht e
    subst i
    have h1 := (g.row _).simple _ ha.le _ ht e
    have h2 := (g.row _).simple _ ha _ ht.le u
    omega

theorem single_hits (c : Cut D U A B) (small : c.wall.card < h) (p : Fin h)
    (hit : ∀ i, i ≠ p → (g.row i).Hit c.wall) :
    ∃ f : Fin h → ℕ, ∀ i t, t ≤ (g.row i).len → (g.row i).node t ∈ c.wall →
      i ≠ p ∧ t = f i := by
  unfold Track.Hit at hit
  choose! f hf using hit
  let S := univ.erase p
  let z (i : Fin h) := (g.row i).node (f i)
  have ok {i} (hi : i ∈ S) : f i ≤ (g.row i).len ∧ z i ∈ c.wall :=
    hf i (mem_erase.mp hi).1
  have inj : Set.InjOn z S := fun _ hi _ hj eq => g.sep _ (ok hi).1 _ (ok hj).1 eq
  have sz : (S.image z).card = h-1 := by
    rw [card_image_of_injOn inj]
    unfold S
    rw [card_erase_of_mem (mem_univ _),card_univ,
      Fintype.card_fin]
  have eq : S.image z = c.wall :=
    eq_of_subset_of_card_le (image_subset_iff.mpr fun _ hi => (ok hi).2) (by omega)
  refine ⟨f,?_⟩
  intro i t ht hc
  rw [← eq] at hc
  obtain ⟨j,hj,e⟩ := mem_image.mp hc
  have ji := g.sep _ (ok hj).1 _ ht e
  subst j
  exact ⟨(mem_erase.mp hj).1,(g.row _).simple _ ht _ (ok hj).1 e.symm⟩

end Rails

end TensorFrontier.Route
