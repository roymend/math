import TensorFrontier.Branches
import TensorFrontier.SplitGrid

/-! # Packing disjoint squares into an ordinary square grid -/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom
open Pattern
variable {P : Pattern} {G : IncidenceGraph} {V : Type} {E : V → V → Prop}

theorem Pattern.Connected.bridge {A B : Finset P.V} (a : Connected A) (b : Connected B)
    (h : ∃ x ∈ A, ∃ y ∈ B, P.Adj x y) : Connected (A ∪ B) := by
  obtain ⟨x,hx,y,hy,j⟩ := h
  have edge : Joined (A ∪ B) x y :=
    ⟨_,Way.one (mem_union_left _ hx) (mem_union_right _ hy) j⟩
  have via (v) (hv : v ∈ A ∪ B) : Joined (A ∪ B) x v := by
    rcases mem_union.mp hv with l|r
    · exact (a _ hx _ l).mono subset_union_left
    · exact edge.trans ((b _ hy _ r).mono subset_union_right)
  exact fun v hv w hw => (via v hv).symm.trans (via w hw)

def Minor.restrict {W : Type} {R : W → W → Prop} (M : Minor P E) (f : W → V)
    (inj : Function.Injective f) (ok : ∀ u v, R u v → E (f u) (f v)) : Minor P R where
  bag u := M.bag (f u)
  nonempty _ := M.nonempty _
  connected _ := M.connected _
  separate hx hy := inj (M.separate hx hy)
  join h := M.join (ok _ _ h)

abbrev Square (n : ℕ) := Fin n × Fin n

def adjacent (n : ℕ) (a b : Square n) :=
  (a.1 = b.1 ∧ a.2.val + 1 = b.2.val) ∨ (a.2 = b.2 ∧ a.1.val + 1 = b.1.val)

namespace Minor
variable {L n : ℕ}

def rect (pos : 0 < L) (u : Fin L × Square n) : Square (L*n) :=
  (finProdFinEquiv (u.1,u.2.1), u.2.2.castLE (Nat.le_mul_of_pos_left n pos))

theorem rect_inj (pos : 0 < L) : Function.Injective (rect (n := n) pos) := by
  rintro ⟨i,a,b⟩ ⟨j,c,d⟩ h
  obtain ⟨l,r⟩ := Prod.mk.inj h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (finProdFinEquiv.injective l)
  exact congrArg (fun x => (i,a,x)) (Fin.ext (congrArg (@Fin.val (L*n)) r))

theorem rect_edge (pos : 0 < L) (u v : Fin L × Square n) (h : copies L (adjacent n) u v) :
    adjacent (L*n) (rect pos u) (rect pos v) := by
  rcases u with ⟨i,a,b⟩
  rcases v with ⟨j,c,d⟩
  change i = j ∧ adjacent _ (a,b) (c,d) at h
  obtain ⟨rfl,h⟩ := h
  change (a = c ∧ b.val + 1 = d.val) ∨ (b = d ∧ a.val + 1 = c.val) at h
  rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · exact Or.inl ⟨rfl,h⟩
  · exact Or.inr ⟨rfl,by simp [rect]; omega⟩

def squares (M : Minor P (adjacent (L*n))) (pos : 0 < L) :
    Minor P (copies L (adjacent n)) :=
  M.restrict _ (rect_inj pos) (rect_edge pos)

end Minor
end TensorFrontier.Hom
