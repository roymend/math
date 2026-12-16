import TensorFrontier.OrbitCircuits

/-!
# Addresses of gates in the dynamic program

The layer and an ordered list of indices determine a gate. The indices
move with the input permutation. This extra information lets us make
the constructed circuits rigid, even for formulas without multiedges.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Sym


variable {n : ℕ} {G H : Type} {L : Γ n → Equiv.Perm G} {M : Γ n → Equiv.Perm H}

structure Address (n : ℕ) {G : Type} (L : Γ n → Equiv.Perm G) where
  C : Type
  I : Type
  [colors : Fintype C]
  [labels : Fintype I]
  [live : Nonempty I]
  color : G → C
  code : G → I → Option (Name n)
  stable : ∀ π g, color (L π g) = color g
  rename : ∀ π g i, code (L π g) i = (code g i).map (ix π)
  faithful : ∀ g h, color g = color h → (∀ i, code g i = code h i) → g = h

attribute [instance] Address.colors Address.labels Address.live

def Address.trivial (n : ℕ) : Address n (fun _ => (1 : Equiv.Perm Unit)) where
  C := Unit
  I := Unit
  color := id
  code _ _ := none
  stable _ _ := rfl
  rename _ _ _ := rfl
  faithful _ _ h _ := h

def Address.plus (A : Address n L) (B : Address n M) :
    Address n (fun π => Equiv.sumCongr (L π) (M π)) where
  C := A.C ⊕ B.C
  I := A.I ⊕ B.I
  color := Sum.map A.color B.color
  code := Sum.elim (fun g => Sum.elim (A.code g) (fun _ => none))
    (fun h => Sum.elim (fun _ => none) (B.code h))
  stable := by
    rintro π (g|h)
    · exact congrArg Sum.inl (A.stable π g)
    · exact congrArg Sum.inr (B.stable π h)
  rename := by
    rintro π (g|h) (i|j)
    · exact A.rename π g i
    · rfl
    · rfl
    · exact B.rename π h j
  faithful := by
    rintro (g|g) (h|h) e f
    · exact congrArg Sum.inl (A.faithful g h (Sum.inl.inj e) (fun i => f (.inl i)))
    · exact (Sum.inl_ne_inr e).elim
    · exact (Sum.inr_ne_inl e).elim
    · exact congrArg Sum.inr (B.faithful g h (Sum.inr.inj e) (fun i => f (.inr i)))


end TensorFrontier.Hom.Sym
