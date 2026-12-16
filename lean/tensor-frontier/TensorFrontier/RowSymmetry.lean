import TensorFrontier.RowGates

/-! # Unique lifts of row and column permutations -/
noncomputable section
open Finset Equiv MvPolynomial
open scoped Classical BigOperators
namespace TensorFrontier.Counting

variable {n m : ℕ}


namespace Interp
variable {S : Finset ℚ}

open Gate

def send (σ : Perm (Fin n)) : Gate n S → Gate n S
  | base i => base (σ i)
  | scaled t i => scaled t (σ i)
  | shift t i => shift t (σ i)
  | product t => product t
  | weight t => weight t
  | total => total

def move (σ : Perm (Fin n)) : Perm (Gate n S) where
  toFun := send σ
  invFun := send σ.symm
  left_inv g := by cases g <;> simp [send]
  right_inv g := by cases g <;> simp [send]

theorem full_image (σ : Perm (Fin n)) : univ.image σ = univ := by
  ext i
  obtain ⟨j,rfl⟩ := σ.surjective i
  simp

theorem moves (π : Moves n m) (hs : S.Nonempty) (c : ℚ → ℚ) :
    (network n m hs c).Extends π (move π.1) := by
  refine ⟨rfl,?_,?_,?_⟩
  · intro g
    cases g <;> rfl
  · intro g
    cases g with
    | base i =>
      change univ.image (cell (m := m) (π.1 i)) =
        (univ.image (cell i)).image (relabel π)
      rw [image_image]
      change _ = univ.image (cell (π.1 i) ∘ π.2)
      rw [← image_image, full_image]
    | _ => simp [network,inputs,move,send,relabel]
  · intro g
    cases g with
    | product t =>
      change univ.image (shift (n := n) t) = (univ.image (shift t)).image (move π.1)
      rw [image_image]
      change _ = univ.image (shift t ∘ π.1)
      rw [← image_image, full_image]
    | _ => simp [network,children,move,send,image_image,Function.comp_def]

theorem cell_id (hm : 0 < m) (i j : Fin n)
    (h : univ.image (cell (m := m) i) = univ.image (cell j)) : i = j := by
  have e : cell i (⟨0,hm⟩ : Fin m) ∈ univ.image (cell j) :=
    h ▸ mem_image_of_mem _ (mem_univ _)
  obtain ⟨_,_,eq⟩ := mem_image.mp e
  exact (Prod.mk.inj (Sum.inr.inj eq)).1.symm

theorem layer_id (hn : 0 < n) (s t : ↥S)
    (h : univ.image (shift (n := n) s) = univ.image (shift t)) : s = t := by
  have e : shift s (⟨0,hn⟩ : Fin n) ∈ univ.image (shift t) :=
    h ▸ mem_image_of_mem _ (mem_univ _)
  obtain ⟨_,_,eq⟩ := mem_image.mp e
  exact (shift.inj eq).1.symm

theorem distinct (hn : 0 < n) (hm : 0 < m) (hs : S.Nonempty) (c : ℚ → ℚ) :
    (network n m hs c).Distinct := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have hn' : (univ : Finset (Fin n)) ≠ ∅ := univ_nonempty.ne_empty
  have hm' : (univ : Finset (Fin m)) ≠ ∅ := univ_nonempty.ne_empty
  intro g h
  change times g = times h → inputs m c g = inputs m c h →
    children g = children h → g = h
  cases g <;> cases h <;> simp [times,inputs,children,hn',hm']
  all_goals first
    | exact cell_id hm _ _
    | exact layer_id hn _ _
    | grind

theorem rigid (hn : 0 < n) (hm : 0 < m) (hs : S.Nonempty) (c : ℚ → ℚ) :
    (network n m hs c).Rigid :=
  Network.rigid_of_distinct _ (distinct hn hm hs c) (fun π => ⟨_,moves π hs c⟩)

end Interp
end TensorFrontier.Counting
