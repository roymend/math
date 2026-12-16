import PrimeBounds.Tests

/-!
# Polynomially many stopping patterns
-/
noncomputable section
open scoped Classical BigOperators
namespace PrimeBounds
namespace Path
open Circuit.Solve
variable {k : ℕ}

abbrev Seed (k : ℕ) := Option (Vertex k) × Option (Edge k) × Option (Edge k)

def extra (P : Finset (Slot k)) : Option (Edge k) → Finset (Slot k)
  | none => P
  | some j => insert (B j) P

def decode (s : Seed k) := extra (extra (s.1.elim ∅ post) s.2.1) s.2.2

theorem Live.seed {P : Finset (Slot k)} (h : Live P) : ∃ s, decode s = P := by
  cases h with
  | start => exact ⟨(none,none,none),rfl⟩
  | early j => exact ⟨(none,some j,none),rfl⟩
  | afterA i => exact ⟨(some i,none,none),rfl⟩
  | one r j _ => exact ⟨(some r,some j,none),rfl⟩
  | two r j l _ _ _ => exact ⟨(some r,some j,some l),rfl⟩

abbrev Code (k : ℕ) := (Slot k × Slot k) ⊕ (Seed k × Slot k)

def choice : Code k → Cut (Slot k)
  | .inl (i,j) => .pair i j
  | .inr (s,.inl i) => .single (decode s) (A i)
  | .inr (s,.inr j) => .split (insert (B j) (decode s))

def menu (k : ℕ) := (Finset.univ.image (choice (k:=k))).filter Legal

theorem listed (x : Code k) (h : Legal (choice x)) : choice x ∈ menu k :=
  Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),h⟩

theorem menu_legal {c : Cut (Slot k)} (h : c ∈ menu k) : Legal c := (Finset.mem_filter.mp h).2

theorem menu_size (k : ℕ) : (menu k).card ≤ (2*k+2)^4 := by
  have he : (menu k).card ≤ Fintype.card (Code k) := by
    unfold menu
    apply le_trans (Finset.card_filter_le ..)
    exact Finset.card_image_le.trans (by simp)
  apply he.trans
  simp only [Code,Seed,Slot,Vertex,Edge,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_option]
  ring_nf
  gcongr <;> norm_num

theorem menu_nonempty (k : ℕ) (hk : 0 < k) : (menu k).Nonempty :=
  ⟨_,listed (.inl (A 0,B ⟨0,hk⟩)) (not_AB _ _)⟩

def policy (k : ℕ) : Strategy (order k) (menu k) where
  live := Live
  start := .start
  pairs i j h := listed (.inl (i,j)) h
  step := by
    rintro P (i|j) h ne
    · rcases h.test_A i ne with hc|cont
      · obtain ⟨s,rfl⟩ := h.seed
        exact .inl (listed (.inr (s,A i)) hc)
      · exact .inr (.inr cont)
    · rcases h.test_B j ne with hc|cont
      · obtain ⟨s,rfl⟩ := h.seed
        exact .inr (.inl (listed (.inr (s,B j)) hc))
      · exact .inr (.inr cont)

end Path
end PrimeBounds
