import TensorFrontier.RailCut

/-! # The order forced on all rows by one indispensable edge -/
noncomputable section
open Finset
open scoped Classical
namespace TensorFrontier.Route
variable {V : Type} {E D : V → V → Prop} {U A B S T L R : Finset V}
  {x y z : V} {k n : ℕ}
variable {h d r m N : ℕ} {I J : Type}

namespace Rails
variable (g : Rails E U A B h) {p : Fin h} {a b t : ℕ}

def Ordered (L R : Finset V) := ∀ i a, a ≤ (g.row i).len → (g.row i).node a ∈ L →
  ∀ b, b ≤ (g.row i).len → (g.row i).node b ∈ R → a < b

theorem split_at (ht : t < (g.row p).len) (c : Cut (g.minus p t) U A B)
    (small : c.wall.card < h) :
    (∀ a ≤ t, (g.row p).node a ∈ c.left) ∧
    (∀ b, t < b → b ≤ (g.row p).len → (g.row p).node b ∈ c.right) ∧
    g.Ordered c.left c.right := by
  have hit (i) (ne : i ≠ p) : (g.row i).Hit c.wall :=
    (g.row i).must_hit c fun _ ha => g.keep ht ha (Or.inl ne)
  obtain ⟨f,hf⟩ := g.single_hits c small p hit
  have clear (a) (ha : a ≤ (g.row p).len) : (g.row p).node a ∉ c.wall :=
    fun m => (hf _ _ ha m).1 rfl
  have left (a) (l : a ≤ t) : (g.row p).node a ∈ c.left :=
    (g.row p).prefix_left c (by omega)
      (fun _ h => clear _ (by omega)) (fun _ h => g.keep ht (by omega) (Or.inr (by omega)))
  have right (b) (l : t < b) (u : b ≤ (g.row p).len) : (g.row p).node b ∈ c.right :=
    (g.row p).suffix_right c u (fun _ _ h => clear _ h)
      (fun _ l' h => g.keep ht h (Or.inr (by omega)))
  refine ⟨left,right,?_⟩
  intro i a ha l b hb r
  by_cases ip : i = p
  · subst i
    have la := le_of_not_gt (fun h => c.apart l (right a h ha))
    have rb := lt_of_not_ge (fun h => c.apart (left b h) r)
    exact la.trans_lt rb
  have first : a ≤ f i := by
    by_contra! lt
    apply c.apart l
    exact (g.row i).suffix_right c ha
      (fun u v w m => by have := (hf _ _ w m).2;omega)
      (fun _ _ w => g.keep ht w (Or.inl ip))
  have last : f i ≤ b := by
    by_contra! lt
    apply (fun q => c.apart q r)
    exact (g.row i).prefix_left c hb
      (fun u v m => by have := (hf i u (by omega) m).2;omega)
      (fun _ w => g.keep ht (by omega) (Or.inl ip))
  exact (first.trans last).lt_of_ne (by rintro rfl;exact c.apart l r)

end Rails

namespace Columns
variable (p : Columns E U J) {j : J}

/-- If a connected column avoids the wall, it stays on its initial side. -/
theorem contained (pres : Preserves p D) (c : Cut D U A B) (x : V)
    (hx : x ∈ p.bag j) (l : x ∈ c.left) (miss : ∀ y ∈ p.bag j, y ∉ c.wall) :
    p.bag j ⊆ c.left := by
  intro y hy
  refine (pres.solid j hx hy).closed (Q := fun v => v ∈ c.left) l ?_
  intro a _ ha b hb e
  exact (c.cases_at (p.inside j hb)).resolve_right
    fun u => u.elim (fun v => c.no ha v e) (miss _ hb)

theorem miss_many (S : Finset J) (T : Finset V) :
    ∃ X ⊆ S, S.card ≤ X.card + T.card ∧ ∀ j ∈ X, ∀ x ∈ p.bag j, x ∉ T := by
  let F (j) := ∃ x ∈ p.bag j, x ∈ T
  let Y := S.filter F
  have u (j) (hj : j ∈ Y) : ∃ x ∈ p.bag j, x ∈ T := (mem_filter.mp hj).2
  have size : Y.card ≤ T.card := by
    choose f hf ht using fun j : Y => u j.val j.property
    have inj : Function.Injective f := by
      intro a b eq
      exact Subtype.ext (p.sep (hf a) (eq.symm ▸ hf b))
    have := card_le_card_of_injOn f (s := univ) (t := T) (fun i _ => ht i) inj.injOn
    simpa using this
  have sub : Y ⊆ S := filter_subset ..
  refine ⟨S \ Y,sdiff_subset,by have := card_sdiff_add_card_eq_card sub;omega,?_⟩
  intro j hj x hx t
  obtain ⟨a,b⟩ := mem_sdiff.mp hj
  exact b (mem_filter.mpr ⟨a,show F j from ⟨x,hx,t⟩⟩)

end Columns

end TensorFrontier.Route
