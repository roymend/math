import TensorFrontier.ColoredPolynomial

/-!
# Coloring arbitrary sets of k-subsets

A single coloring with k colors keeps at least a k⁻ᵏ fraction of
any list of distinct k-subsets. Each surviving set has a unique
color-ordered tuple. No division in the coefficient field is needed.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Rainbow
open Robust

variable {k n r : ℕ} {F : Type} [Field F] {S E : Finset (Fin n)} {c : Fin n → Fin k}
  {x y : Word k n}

def vertices (x : Word k n) := univ.image x

def Valid (c : Fin n → Fin k) (x : Word k n) := ∀ i, c (x i) = i

def Good (c : Fin n → Fin k) (S : Finset (Fin n)) := Set.InjOn c ↑S

def weights (c : Fin n → Fin k) (w : Finset (Fin n) → F) (x : Word k n) :=
  if Valid c x then w (vertices x) else 0

def active (k : ℕ) (w : Finset (Fin n) → F) :=
  ((univ : Finset (Fin n)).powersetCard k).filter (fun S => w S ≠ 0)

theorem Valid.inj (v : Valid c x) : Function.Injective x :=
  Function.LeftInverse.injective (g := c) v

theorem Valid.size (v : Valid c x) : (vertices x).card = k := by
  rw [vertices,card_image_of_injective _ v.inj,card_univ,Fintype.card_fin]

theorem Valid.good (v : Valid c x) : Good c (vertices x) := by
  intro u hu t ht eq
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  obtain ⟨j,_,rfl⟩ := mem_image.mp ht
  rw [v i,v j] at eq
  rw [eq]

theorem Valid.unique (v : Valid c x) (w : Valid c y) (eq : vertices x = vertices y) :
    x = y := by
  funext i
  apply v.good
  · exact mem_image_of_mem x (mem_univ i)
  · change y i ∈ vertices x
    rw [eq]
    exact mem_image_of_mem y (mem_univ i)
  · rw [v i,w i]

theorem Good.tuple (g : Good c S) (hs : S.card = k) :
    ∃ x, Valid c x ∧ vertices x = S := by
  have h : S.image c = univ := eq_univ_of_card _ (by
    rw [card_image_of_injOn g,Fintype.card_fin,hs])
  have all (i : Fin k) : ∃ a ∈ S, c a = i :=
    mem_image.mp (h.symm ▸ mem_univ i : i ∈ S.image c)
  choose x hx hv using all
  have v : Valid c x := hv
  exact ⟨x,v,eq_of_subset_of_card_le (image_subset_iff.mpr (fun i _ => hx i))
    (by rw [v.size,hs])⟩

theorem many (hs : S.card = k) :
    k^(n-k) ≤ (univ.filter (fun c : Fin n → Fin k => Good c S)).card := by
  let e : S ≃ Fin k := Fintype.equivFinOfCardEq (by simpa using hs)
  let A := Fintype.piFinset (fun i => if h : i ∈ S then {e ⟨i,h⟩} else univ)
  have one {c : Fin n → Fin k} (hc : c ∈ A) {i : Fin n} (hi : i ∈ S) :
      c i = e ⟨i,hi⟩ := by
    have t := Fintype.mem_piFinset.mp hc i
    simpa [hi] using t
  have sub : A ⊆ univ.filter (fun c : Fin n → Fin k => Good c S) := by
    intro c hc
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro i hi j hj eq
    rw [one hc hi,one hc hj] at eq
    exact congrArg Subtype.val (e.injective eq)
  have card : A.card = k^(n-k) := by
    have p (i : Fin n) :
        (if h : i ∈ S then {e ⟨i,h⟩} else (univ : Finset (Fin k))).card =
        if i ∈ S then 1 else k := by split <;> simp
    unfold A
    rw [Fintype.card_piFinset]
    simp_rw [p]
    rw [prod_ite]
    have comp : (univ.filter (fun i => i ∉ S)).card = n-k := by
      rw [← sdiff_eq_filter,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hs]
    simp [comp]
  exact card.ge.trans (card_le_card sub)

theorem kept (k : ℕ) (c : Fin n → Fin k) (w : Finset (Fin n) → F) :
    ((active k w).filter (Good c)).card ≤ (support (weights c w)).card := by
  apply le_trans _ (card_image_le (s := support (weights c w)) (f := vertices))
  apply card_le_card
  intro S h
  obtain ⟨a,g⟩ := mem_filter.mp h
  obtain ⟨mem,nz⟩ := mem_filter.mp a
  obtain ⟨x,v,rfl⟩ := g.tuple (mem_powersetCard.mp mem).2
  exact mem_image.mpr ⟨x,(supported ..).mpr (by simpa [weights,v] using nz),rfl⟩

theorem color (hk : 0 < k) (hn : k ≤ n) (w : Finset (Fin n) → F) :
    ∃ c : Fin n → Fin k, (active k w).card ≤ k^k * (support (weights c w)).card := by
  have : NeZero k := ⟨hk.ne'⟩
  obtain ⟨c,_,maximal⟩ := univ.exists_max_image
    (fun c : Fin n → Fin k => (support (weights c w)).card) univ_nonempty
  refine ⟨c,Nat.le_of_mul_le_mul_left (c := k^(n-k)) ?_ (by positivity)⟩
  calc
    _ = ∑ _ ∈ active k w, k^(n-k) := by simp [mul_comm]
    _ ≤ ∑ S ∈ active k w, (univ.filter (fun c : Fin n → Fin k => Good c S)).card :=
      sum_le_sum fun _ h => many (mem_powersetCard.mp (mem_filter.mp h).1).2
    _ = ∑ g : Fin n → Fin k, ((active k w).filter (Good g)).card := by
      simp only [card_filter]
      rw [sum_comm]
    _ ≤ ∑ _ : Fin n → Fin k, (support (weights c w)).card :=
      sum_le_sum fun g hg => (kept k g w).trans (maximal g hg)
    _ = _ := by
      rw [← mul_assoc,← pow_add,Nat.sub_add_cancel hn]
      simp

end TensorFrontier.Rainbow
