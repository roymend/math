import PrimeBounds.Collection

/-! # A fixed product list controls every Taylor layer through degree four -/
noncomputable section
open scoped Classical BigOperators
open MvPolynomial
namespace PrimeBounds
namespace Circuit
variable {K I F : Type} [Field K] [Field F]





variable {G : Finset ((RF K I) × (RF K I))}


def quad (G : Finset ((RF K I) × (RF K I))) (g : ↥G) : (I → (RF K I)) → (RF K I) := part 1 g.val.1 * part 1 g.val.2

def orient (G : Finset ((RF K I) × (RF K I))) : (↥G ⊕ ↥G) → (RF K I) × (RF K I) :=
  Sum.elim Subtype.val (fun g => g.val.swap)

def cubic (G : Finset ((RF K I) × (RF K I))) (a : ↥G ⊕ ↥G) : (I → (RF K I)) → (RF K I) :=
  part 1 (orient G a).1 * part 2 (orient G a).2

def lower (G : Finset ((RF K I) × (RF K I))) (x : (RF K I)) : Prop :=
  part 2 x ∈ combos (quad G) ∧ part 3 x ∈ combos (cubic G)

def layers (G : Finset ((RF K I) × (RF K I))) (x : (RF K I)) : Prop :=
  lower G x ∧ part 4 x ∈ collected (quad G) (cubic G)

def rest (n : ℕ) (x y : (RF K I)) := part n (x*y) - x • part n y - y • part n x

theorem rest2 {x y : (RF K I)} (h : (x,y) ∈ G) : rest 2 x y ∈ combos (quad G) := by
  have e : rest 2 x y = quad G ⟨(x,y),h⟩ := by
    funext v
    simp only [rest,quad,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,part2]
    ring
  rw [e]
  exact gen ..

theorem rest3 {x y : (RF K I)} (h : (x,y) ∈ G) : rest 3 x y ∈ combos (cubic G) := by
  let i : ↥G := ⟨(x,y),h⟩
  have e : rest 3 x y = cubic G (.inl i) + cubic G (.inr i) := by
    funext v
    change part 3 (x*y) v - x * part 3 y v - y * part 3 x v =
      part 1 x v * part 2 y v + part 1 y v * part 2 x v
    rw [part3]; ring
  rw [e]
  exact Submodule.add_mem _ (gen ..) (gen ..)

theorem rest4 {x y : (RF K I)} (hx : lower G x) (hy : lower G y) :
    rest 4 x y ∈ collected (quad G) (cubic G) := by
  have e : rest 4 x y = part 1 x * part 3 y + part 2 x * part 2 y +
      part 1 y * part 3 x := by
    funext v
    simp only [rest,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,Pi.add_apply,part4]
    ring
  rw [e]
  exact Submodule.add_mem _
    (Submodule.add_mem _ (one_three (variation x) hy.2) (two_two hx.1 hy.1))
    (one_three (variation y) hx.2)

variable {M : Submodule (RF K I) ((I → (RF K I)) → (RF K I))} {x y : (RF K I)} {n : ℕ}

theorem forward (h : rest n x y ∈ M) (hx : part n x ∈ M) (hy : part n y ∈ M) :
    part n (x*y) ∈ M := by
  have := M.add_mem (M.add_mem h (M.smul_mem y hx)) (M.smul_mem x hy)
  simpa only [rest,sub_add_cancel] using this

theorem backward (hn : y ≠ 0) (h : rest n (x/y) y ∈ M) (hx : part n x ∈ M)
    (hy : part n y ∈ M) : part n (x/y) ∈ M := by
  unfold rest at h
  rw [div_mul_cancel₀ _ hn] at h
  have e := M.sub_mem (M.sub_mem hx (M.smul_mem (x/y) hy)) h
  simpa only [sub_sub_cancel,inv_smul_smul₀ hn] using M.smul_mem y⁻¹ e

theorem linear {a : (RF K I)} (ha : a ∈ constants K I) (hx : part n x ∈ M) (hy : part n y ∈ M) :
    part n (x+a*y) ∈ M := by
  obtain ⟨a,rfl⟩ := ha
  rw [show part n (x + val K I a*y) = part n x + val K I a • part n y by
    funext v; simp]
  exact M.add_mem hx (M.smul_mem _ hy)

theorem start_layer (hx : x ∈ initial (constants K I)) (hn : 2 ≤ n) :
    part n x ∈ M := by
  have e : part n x = 0 := by
    funext v
    rcases hx with ⟨a,rfl⟩|⟨i,rfl⟩ <;> simp [show n ≠ 0 by omega,show n ≠ 1 by omega]
  rw [e]
  exact M.zero_mem

theorem all_layers {T : Set (RF K I)} (h : Recipes (constants K I) (initial (constants K I)) T G) :
    ∀ x ∈ T, layers G x := by
  apply h
  · intro x hx
    exact ⟨⟨start_layer hx le_rfl,start_layer hx (by decide)⟩,start_layer hx (by decide)⟩
  · rintro a ha x y ⟨⟨x2,x3⟩,x4⟩ ⟨⟨y2,y3⟩,y4⟩
    exact ⟨⟨linear ha x2 y2,linear ha x3 y3⟩,linear ha x4 y4⟩
  · intro x y hxy hx hy
    exact ⟨⟨forward (rest2 hxy) hx.1.1 hy.1.1,forward (rest3 hxy) hx.1.2 hy.1.2⟩,
      forward (rest4 hx.1 hy.1) hx.2 hy.2⟩
  · intro x y hxy hn hx hy
    have hz : lower G (x/y) := ⟨backward hn (rest2 hxy) hx.1.1 hy.1.1,
      backward hn (rest3 hxy) hx.1.2 hy.1.2⟩
    exact ⟨hz,backward hn (rest4 hz hy.1) hx.2 hy.2⟩

end Circuit
end PrimeBounds
