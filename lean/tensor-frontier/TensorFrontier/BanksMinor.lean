import TensorFrontier.Mesh
import TensorFrontier.Reroute

/-! # Routing between banks gives the desired minor directly -/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom
open Pattern Route
namespace Mesh
variable {P : Pattern} {w k : ℕ} {x y z : P.V}

variable {I : Type} {i j : I} {C A B D S T : Finset P.V} {H : I → Finset P.V}

variable [Fintype I] {m d : ℕ}

theorem Rich.routed (h : Rich k C H) (E : I → I → Prop) {Y : I × I → Finset P.V}
    (r : Routes P.Adj C (fun a => near (H a.1)) (fun a => near (H a.2)) univ Y) :
    Nonempty (Minor P E) := by
  let K (i) := H i ∪ univ.biUnion (fun j => Y (i,j))
  have sub (i) : H i ⊆ K i := subset_union_left
  have join (i j) : Y (i,j) ⊆ K i :=
    fun _ hx => mem_union_right _ (mem_biUnion.mpr ⟨_,mem_univ _,hx⟩)
  have packet (i j) : Pack P.Adj C (near (H i)) (near (H j)) (Y (i,j)) := r.packet (mem_univ (i,j))
  have locate {i x} (hx : x ∈ K i) : x ∈ H i ∨ ∃ j, x ∈ Y (i,j) := by
    rcases mem_union.mp hx with t|t
    · exact Or.inl t
    obtain ⟨j,_,m⟩ := mem_biUnion.mp t
    exact Or.inr ⟨_,m⟩
  refine ⟨⟨K,fun i => (h.live i).mono (sub i),?_,?_,?_⟩⟩
  · intro i
    obtain ⟨z,hz⟩ := h.live i
    have toZ (x) (hx : x ∈ K i) : Reach P.Adj (K i) x z := by
      rcases locate hx with t|⟨j,t⟩
      · exact (h.solid i t hz).extend (sub _)
      obtain ⟨y,hy,u⟩ := (packet i j).start
      obtain ⟨v,hv,e⟩ := near_iff.mp u
      exact (((packet i j).solid t hy).extend (join i j)).join
        (.step (join i j hy) e ((h.solid i hv hz).extend (sub i)))
    exact Sweep.connected fun x hx y hy => (toZ x hx).join ((toZ y hy).rev (Sweep.adjSym P))
  · intro i j x hx hy
    rcases locate hx with t|⟨a,t⟩ <;> rcases locate hy with u|⟨b,u⟩
    · exact h.sep t u
    · exact (h.out t ((packet j b).inside u)).elim
    · exact (h.out u ((packet i a).inside t)).elim
    · exact congrArg Prod.fst (r.sep (mem_univ _) (mem_univ _) t u)
  · intro i j _
    obtain ⟨x,hx,u⟩ := (packet i j).finish
    obtain ⟨y,hy,e⟩ := near_iff.mp u
    exact ⟨x,join i j hx,y,sub j hy,e⟩

def capacity (I : Type) [Fintype I] (m d : ℕ) :=
  reserve (I × I) m d (Fintype.card (I × I))

theorem alternative (E : I → I → Prop) (pos : 0 < m)
    (bad : ¬P.Width .circuit (Fintype.card I*capacity I m d+capacity I m d))
    (no : ¬ Nonempty (Route.Crossing P.Adj m d)) : Nonempty (Minor P E) := by
  have hp : 0 < capacity I m d := reserve_pos ..
  obtain ⟨C,H,h⟩ := of_width hp bad
  obtain ⟨Y,r⟩ := reroute (Sweep.adjSym P) pos no (U := C) (X := univ)
    (F := fun i : I × I => near (H i.1)) (G := fun i => near (H i.2))
    (by intro i _;rw [card_univ];exact h.linked _ _)
  exact h.routed E r

end Mesh
end TensorFrontier.Hom
