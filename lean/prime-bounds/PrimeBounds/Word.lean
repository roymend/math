import PrimeBounds.Program
/-!
# An iterated matrix product as a list of wires

Each matrix position gets two indices. The two terminals use the two
indices of the extra position. A row names all indices, matched or not.
-/
noncomputable section
open scoped Classical BigOperators
open MvPolynomial
namespace PrimeBounds
namespace Circuit
variable {K I F : Type} [Field K] [Field F]

namespace Solve
open Circuit

variable {J L : Type} {d : ℕ}

abbrev Leg (J : Type) := Option J × Bool
abbrev Row (J L : Type) := Leg J → L

def initial (J : Type) : Leg J := (none,false)
def terminal (J : Type) : Leg J := (none,true)

variable (σ : J ≃ Fin d)

def leftEnd : ℕ → Leg J
  | 0 => initial J
  | i+1 => if h : i < d then (some (σ.symm ⟨i,h⟩),true) else terminal J

def rightEnd (i : ℕ) : Leg J :=
  if h : i < d then (some (σ.symm ⟨i,h⟩),false) else terminal J

@[simp] theorem left_zero : leftEnd σ 0 = initial J := rfl

@[simp] theorem right_last : rightEnd σ d = terminal J := by simp [rightEnd]

@[simp] theorem left_succ (i : J) : leftEnd σ ((σ i).val + 1) = (some i,true) := by
  simp [leftEnd]

@[simp] theorem right_here (i : J) : rightEnd σ (σ i).val = (some i,false) := by
  simp [rightEnd]

def link (s : Fin (d+1) × Bool) : Leg J :=
  if s.2 then rightEnd σ s.1.val else leftEnd σ s.1.val

def wireEnds [Fintype J] : (Fin (d+1) × Bool) ≃ Leg J := Equiv.ofBijective (link σ) (by
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  constructor
  · rintro ⟨(_|i),(_|_)⟩
    · exact ⟨(0,false),rfl⟩
    · exact ⟨(Fin.last d,true),right_last σ⟩
    · exact ⟨((σ i).castSucc,true),right_here σ i⟩
    · exact ⟨((σ i).succ,false),left_succ σ i⟩
  · simp [Leg,Fintype.card_congr σ])

def trail (r : Row J L) (b : ℕ) : Prop :=
  ∀ t : ℕ, b ≤ t → t ≤ d → r (leftEnd σ t) = r (rightEnd σ t)

theorem trail_last (r : Row J L) :
    trail σ r d ↔ r (leftEnd σ d) = r (terminal J) := by
  constructor
  · intro h
    simpa using h d le_rfl le_rfl
  · intro h t h₁ h₂
    rw [le_antisymm h₂ h₁,right_last,h]

theorem trail_next (r : Row J L) {b : ℕ} (hb : b < d) :
    trail σ r b ↔ r (leftEnd σ b) = r (rightEnd σ b) ∧ trail σ r (b+1) := by
  constructor
  · exact fun h => ⟨h b le_rfl hb.le,fun t h₁ h₂ => h t (by omega) h₂⟩
  · rintro ⟨e,h⟩ t h₁ h₂
    rcases h₁.eq_or_lt with rfl|hlt
    · exact e
    · exact h t hlt h₂

def word (F : Type) [Field F] (r : Row J L) : F := if trail σ r 0 then 1 else 0

theorem word_product (r : Row J L) :
    word σ F r = ∏ t : Fin (d+1),
      if r (leftEnd σ t.val) = r (rightEnd σ t.val) then 1 else 0 := by
  rw [Finset.prod_boole]
  unfold word
  congr 1
  exact propext ⟨fun h t _ => h t (Nat.zero_le _) (by omega),fun h t _ ht => h ⟨t,by omega⟩ (Finset.mem_univ _)⟩

end Solve
end Circuit
end PrimeBounds
