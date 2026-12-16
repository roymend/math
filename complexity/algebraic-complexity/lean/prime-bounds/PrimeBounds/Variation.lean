import PrimeBounds.Taylor
/-! # First variations in the rational function field -/
noncomputable section
open scoped Classical BigOperators
open MvPolynomial
namespace PrimeBounds
namespace Circuit
variable {K I F : Type} [Field K] [Field F]

local notation "L" => RF K I


theorem ext_variation (d : L → L)
    (hadd : ∀ x y, d (x+y) = d x + d y) (hmul : ∀ x y, d (x*y) = x*d y + d x*y)
    (hc : ∀ a : K, d (val K I a) = 0) (hx : ∀ i : I, d (input K i) = 0)
    (x : L) : d x = 0 := by
  have hz (p : MvPolynomial I K) : d (embed K I p) = 0 := by
    induction p using MvPolynomial.induction_on with
    | C a => exact hc a
    | add a b ha hb => rw [map_add,hadd,ha,hb,add_zero]
    | mul_X a i ha =>
      rw [map_mul,hmul,ha]
      change _ * d (input K i) + _ = _
      rw [hx,mul_zero,zero_mul,add_zero]
  obtain ⟨p,q,hq,e⟩ := IsFractionRing.div_surjective (MvPolynomial I K) x
  change embed K I p / embed K I q = x at e
  have hn := (map_ne_zero_iff _ embed_inj).mpr (nonZeroDivisors.ne_zero hq)
  have m := hz p
  rw [(div_eq_iff hn).mp e,hmul,hz,mul_zero,zero_add] at m
  exact (mul_eq_zero.mp m).resolve_right hn

theorem part_add_dir (x : L) (u v : I → L) :
    part 1 x (u+v) = part 1 x u + part 1 x v := by
  apply sub_eq_zero.mp
  apply ext_variation (fun x => part 1 x (u+v) - (part 1 x u + part 1 x v)) _ _ _ _ x
  · intros; simp only [part_add]; ring
  · intros; simp only [part1]; ring
  · intros; simp
  · intros; simp

theorem part_scale_dir (x : L) (a : L) (u : I → L) :
    part 1 x (a • u) = a * part 1 x u := by
  apply sub_eq_zero.mp
  apply ext_variation (fun x => part 1 x (a • u) - a * part 1 x u) _ _ _ _ x
  · intros; simp only [part_add]; ring
  · intros; simp only [part1]; ring
  · intros; simp
  · intros; simp

def variation (x : L) : (I → L) →ₗ[L] L where
  toFun := part 1 x
  map_add' := part_add_dir x
  map_smul' := part_scale_dir x

@[simp] theorem variation_apply (x : L) (v) : variation x v = part 1 x v := rfl

/-- Constants for the solve theorem. This includes every input-field
scalar and, in positive characteristic, every p-th power. -/
def still (K I : Type) [Field K] : Set (RF K I) := {x | ∀ v, part 1 x v = 0}

theorem val_still (a : K) : val K I a ∈ still K I := by intro v; simp
theorem zero_still : (0:L) ∈ still K I := by simpa using (val_still (I:=I) (0:K))
theorem one_still : (1:L) ∈ still K I := by simpa using (val_still (I:=I) (1:K))
theorem minus_still : (-1:L) ∈ still K I := by simpa using (val_still (I:=I) (-1:K))

theorem part_pow (x : L) (v : I → L) (n : ℕ) :
    part 1 (x^n) v = (n:L) * x^(n-1) * part 1 x v := by
  induction n with
  | zero => simp [part]
  | succ n ih =>
    rw [pow_succ,part1,ih]
    cases n with
    | zero => simp
    | succ n => simp only [Nat.cast_succ,Nat.succ_sub_one,pow_succ]; ring

theorem pow_still (p : ℕ) [CharP K p] (x : L) : x^p ∈ still K I := by
  intro v
  have hp : (p:L) = 0 := by rw [← map_natCast (val K I) p,CharP.cast_eq_zero, map_zero]
  rw [part_pow,hp,zero_mul,zero_mul]

def partialD (i : I) (x : L) := part 1 x (Pi.single i 1)
@[simp] theorem partial_val (i : I) (a : K) : partialD i (val K I a) = 0 := by simp [partialD]
@[simp] theorem partial_input (i j : I) :
    partialD i (input K j) = if j = i then 1 else 0 := by simp [partialD,Pi.single_apply]

@[simp] theorem partial_add (i : I) (x y : L) :
    partialD i (x+y) = partialD i x + partialD i y := part_add ..

theorem partial_mul (i : I) (x y : L) :
    partialD i (x*y) = x * partialD i y + partialD i x * y := part1 ..

theorem partial_still {a : L} (h : a ∈ still K I) (i : I) : partialD i a = 0 := h _

end Circuit
end PrimeBounds
