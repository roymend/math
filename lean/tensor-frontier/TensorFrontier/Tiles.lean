import TensorFrontier.GridPacking

/-!
# Turning a grid minor into a split-grid minor

In each two-by-two square the northwest corner is the incoming vertex.
Its other three corners form one connected outgoing vertex.
-/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom
open Pattern
variable {P : Pattern} {G : IncidenceGraph} {V : Type} {E : V → V → Prop}

namespace Minor
variable {L n : ℕ} (M : Minor P (copies L (adjacent (2*n))))

def low (i : Fin n) : Fin (2*n) := ⟨2*i.val,by omega⟩
def high (i : Fin n) : Fin (2*n) := ⟨2*i.val+1,by omega⟩

def patch (k : Fin L) (u : Split.V n) :=
  if u.2.2 then
    (M.bag (k,low u.1,high u.2.1) ∪ M.bag (k,high u.1,high u.2.1)) ∪
      M.bag (k,high u.1,low u.2.1)
  else M.bag (k,low u.1,low u.2.1)

theorem patch_nonempty (k : Fin L) (u : Split.V n) : (M.patch k u).Nonempty := by
  unfold patch
  split
  · exact (M.nonempty _).mono subset_union_right
  · exact M.nonempty _

theorem patch_connected (k : Fin L) (u : Split.V n) : Connected (M.patch k u) := by
  unfold patch
  split
  · have a := M.join (u := (k,low u.1,high u.2.1)) (v := (k,high u.1,high u.2.1))
      ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩
    have b := M.join (u := (k,high u.1,low u.2.1)) (v := (k,high u.1,high u.2.1))
      ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩
    apply ((M.connected _).bridge (M.connected _) a).bridge (M.connected _)
    obtain ⟨x,hx,y,hy,adj⟩ := b
    exact ⟨y,mem_union_right _ hy,x,hx,adj.symm⟩
  · exact M.connected _

def address (i j : Fin (2*n)) : Split.V n :=
  (⟨i.val/2,by omega⟩,⟨j.val/2,by omega⟩,decide (i.val%2+j.val%2 > 0))

theorem patch_address {v : P.V} {k : Fin L} {u : Split.V n} (h : v ∈ M.patch k u) :
    ∃ i j, v ∈ M.bag (k,i,j) ∧ address i j = u := by
  rcases u with ⟨a,b,t⟩
  cases t
  · exact ⟨low a,low b,h,by simp [address,low]⟩
  · simp only [patch,↓reduceIte,mem_union] at h
    rcases h with (h|h)|h
    · exact ⟨_,_,h,by simp [address,low,high,Fin.ext_iff]; omega⟩
    · exact ⟨_,_,h,by simp [address,high,Fin.ext_iff]; omega⟩
    · exact ⟨_,_,h,by simp [address,low,high,Fin.ext_iff]; omega⟩

theorem patch_separate {x y : Fin L × Split.V n} {v : P.V}
    (hx : v ∈ M.patch x.1 x.2) (hy : v ∈ M.patch y.1 y.2) : x = y := by
  obtain ⟨i,j,a,h⟩ := M.patch_address hx
  obtain ⟨k,l,b,g⟩ := M.patch_address hy
  obtain ⟨e,f⟩ := Prod.mk.inj (M.separate a b)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj f
  exact Prod.ext e (h.symm.trans g)

open IncidenceGraph

theorem patch_edge (k : Fin L) (e : (Split.graph n).E) :
    ∃ x ∈ M.patch k ((Split.graph n).left e),
    ∃ y ∈ M.patch k ((Split.graph n).right e), P.Adj x y := by
  rcases e with ⟨i,j⟩ | ⟨i,j⟩ | ⟨i,j⟩
  · have a := M.join (u := (k,low i,low j)) (v := (k,low i,high j))
      ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩
    obtain ⟨x,hx,y,hy,adj⟩ := a
    exact ⟨x,hx,y,mem_union_left _ (mem_union_left _ hy),adj⟩
  · have a := M.join (u := (k,low i,high ((path n).left j)))
      (v := (k,low i,low ((path n).right j)))
      ⟨rfl,Or.inl ⟨rfl,by simp [low,high,path]; omega⟩⟩
    obtain ⟨x,hx,y,hy,adj⟩ := a
    exact ⟨x,mem_union_left _ (mem_union_left _ hx),y,hy,adj⟩
  · have a := M.join (u := (k,high ((path n).left j),low i))
      (v := (k,low ((path n).right j),low i))
      ⟨rfl,Or.inr ⟨rfl,by simp [low,high,path]; omega⟩⟩
    obtain ⟨x,hx,y,hy,adj⟩ := a
    exact ⟨x,mem_union_right _ hx,y,hy,adj⟩

def tiles : Minor P (copies L (edgeRel (Split.graph n))) where
  bag u := M.patch u.1 u.2
  nonempty _ := M.patch_nonempty _ _
  connected _ := M.patch_connected _ _
  separate hx hy := M.patch_separate hx hy
  join := by
    rintro ⟨i,u⟩ ⟨j,v⟩ h
    change i=j ∧ edgeRel (Split.graph n) u v at h
    obtain ⟨rfl,e,rfl,rfl⟩ := h
    exact M.patch_edge _ e

end Minor
end TensorFrontier.Hom
