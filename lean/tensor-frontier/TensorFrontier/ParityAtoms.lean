import TensorFrontier.ParityRows

/-! # Local predicates and translations of letters -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj.Parity

abbrev alphabet (k : ℕ) := Fintype.card (Row k)
abbrev Letter (k : ℕ) := Fin (alphabet k)
abbrev Name (k : ℕ) := Label k (alphabet k)
variable {k : ℕ}

def unpack : Letter k ≃ Row k := (Fintype.equivFin (Row k)).symm

def slide (D : Matrix k) (i : Fin k) (a : Letter k) : Letter k :=
  unpack.symm (unpack a + D i)

def move (D : Matrix k) (x : Name k) : Name k := (x.1,slide D x.1 x.2)

theorem slide_twice (D : Matrix k) (i : Fin k) (a : Letter k) :
    slide D i (slide D i a) = a := by
  have t : D i + D i = 0 := funext fun j => twice (D i j)
  simp [slide,add_assoc,t]

theorem move_twice (D : Matrix k) (x : Name k) : move D (move D x) = x := by
  simp [move,slide_twice]

def compatible (c : Row k) (x y : Name k) : Prop :=
  if x.1 = y.1 then x.2 = y.2 ∧ parity x.1 (unpack x.2) = c x.1
  else unpack x.2 y.1 = unpack y.2 x.1

theorem translated {c : Row k} {D : Matrix k} (h : Correct c D)
    (x y : Name k) (e : D x.1 y.1 = D y.1 x.1) :
    compatible 0 x y ↔ compatible c (move D x) (move D y) := by
  rcases x with ⟨i,a⟩
  rcases y with ⟨j,b⟩
  change D i j = D j i at e
  by_cases u : i = j
  · subst j
    simp [compatible,move,slide,add_parity,h i]
  · simp [compatible,move,slide,u,e]

theorem zero_test (i j : Fin k) :
    compatible (0 : Row k) (i,unpack.symm 0) (j,unpack.symm 0) := by
  simp [compatible,parity]

theorem impossible (o : Fin k) (a b : Fin k → Letter k) :
    ¬ ∀ p : Pair k, compatible (unitBit o 1) (p.1,a p.1) (p.2,b p.2) := by
  intro h
  have d (i : Fin k) : a i = b i ∧ parity i (unpack (a i)) = unitBit o 1 i := by
    simpa [compatible] using h (i,i)
  have sym (i j : Fin k) : unpack (a i) j = unpack (a j) i := by
    by_cases t : i = j
    · subst j;rfl
    simpa [compatible,t,← (d j).1] using h (i,j)
  have eq := symmetric_sum (fun i => unpack (a i)) sym
  simp_rw [fun i => (d i).2] at eq
  simp [unitBit] at eq

end TensorFrontier.Hom.Inj.Parity
