import TensorFrontier.MatchingProjection

/-!
# Recovering a single host label in each color

Coverage forces at least one label per color, and the lowest coefficient
prevents two. The surviving contribution factors through two words.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj

open MvPolynomial
variable {A F σ : Type} [Fintype A] [Field F] {k q : ℕ}
  {G : Pattern} {x : Left G k q} {y : Right G k q} {S : Finset G.E}

def rich (f : A → Code k q) := ∀ i : Fin k, ∃ a, (i,a) ∈ used f

theorem rich.size {f : A → Code k q} (h : rich f) : k ≤ (used f).card := by
  choose a ha using h
  let p := fun i : Fin k => (i,a i)
  have inj : Function.Injective p := by
    intro i j e;exact congrArg Prod.fst e
  have h : univ.image p ⊆ used f := image_subset_iff.mpr fun i _ => ha i
  simpa [card_image_of_injective _ inj] using card_le_card h

theorem marks_eq {e : G.E} {p : Pair k} (h : marks G x y e = some p) :
    ∃ a b, x (G.left e) = some (p.1,a) ∧ y (G.right e) = some (p.2,b) := by
  unfold marks at h
  cases u : x (G.left e) with
  | none => simp [u,pair] at h
  | some i =>
    cases v : y (G.right e) with
    | none => simp [v,u,pair] at h
    | some j =>
      simp only [u,v,pair,Option.some.injEq] at h
      subst p
      exact ⟨_,_,rfl,rfl⟩

theorem rich_both (h : covers (marks G x y) S) : rich x ∧ rich y := by
  constructor
  · intro i
    obtain ⟨e,_,r⟩ := h (i,i)
    obtain ⟨a,b,u,v⟩ := marks_eq r
    exact ⟨a,(used_iff _ _).mpr ⟨_,u⟩⟩
  · intro i
    obtain ⟨e,_,r⟩ := h (i,i)
    obtain ⟨a,b,u,v⟩ := marks_eq r
    exact ⟨b,(used_iff _ _).mpr ⟨_,v⟩⟩

variable [NeZero q]

def read (f : A → Code k q) (i : Fin k) : Fin q :=
  if h : ∃ a, (i,a) ∈ used f then h.choose else 0

theorem read_unique {f : A → Code k q} (h : rich f) (hc : (used f).card = k)
    {i : Fin k} {a : Fin q} (ha : (i,a) ∈ used f) : read f i = a := by
  let p := fun j : Fin k => (j,read f j)
  have sub : univ.image p ⊆ used f := by
    refine image_subset_iff.mpr fun j _ => ?_
    change (j,read f j) ∈ used f
    unfold read
    split
    next k => exact k.choose_spec
    next k => exact (k (h j)).elim
  have inj : Function.Injective p := fun _ _ e => congrArg Prod.fst e
  have eq := eq_of_subset_of_card_le sub (by simp [hc,card_image_of_injective _ inj])
  rw [← eq] at ha
  obtain ⟨j,_,e⟩ := mem_image.mp ha
  have u : j = i := congrArg Prod.fst e
  subst j
  exact congrArg Prod.snd e

def target (T : Table k q σ F) (a b : Fin k → Fin q) :=
  ∏ p : Pair k, T (p.1,a p.1) (p.2,b p.2)

theorem entry_product (T : Table k q σ F) (h : colorful (marks G x y) S)
    (u : (used x).card = k) (v : (used y).card = k) :
    ∏ e ∈ S, entries G T x y e = target T (read x) (read y) := by
  choose e he hk using h.2
  have inj : Function.Injective e := by
    intro p q b
    exact Option.some.inj ((hk p).symm.trans (by rw [b,hk]))
  have sub : univ.image e ⊆ S := image_subset_iff.mpr fun p _ => he p
  have eq := eq_of_subset_of_card_le sub (by simp [h.1,card_image_of_injective _ inj])
  rw [← eq,prod_image inj.injOn]
  refine prod_congr rfl fun p _ => ?_
  obtain ⟨a,b,c,d⟩ := marks_eq (hk p)
  obtain ⟨f,g⟩ := rich_both h.2
  rw [entries,c,d,lookup,read_unique f u ((used_iff _ _).mpr ⟨_,c⟩),
    read_unique g v ((used_iff _ _).mpr ⟨_,d⟩)]

end TensorFrontier.Hom.Inj
