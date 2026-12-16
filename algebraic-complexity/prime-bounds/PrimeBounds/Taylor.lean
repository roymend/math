import PrimeBounds.Program
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Basic

/-! # Straight-line Taylor coefficients at an indeterminate input -/
noncomputable section
open scoped Classical BigOperators
open MvPolynomial
namespace PrimeBounds
namespace Circuit
variable {K I F : Type} [Field K] [Field F]

open scoped nonZeroDivisors

abbrev RF (K I : Type) [Field K] := FractionRing (MvPolynomial I K)
def embed (K I : Type) [Field K] : MvPolynomial I K →+* RF K I := algebraMap _ _
def val (K I : Type) [Field K] : K →+* RF K I := (embed K I).comp MvPolynomial.C
def input (K : Type) [Field K] (i : I) := embed K I (MvPolynomial.X i)
def constants (K I : Type) [Field K] := Set.range (val K I)
def initial (C : Set (RF K I)) := C ∪ Set.range (input K (I:=I))

theorem embed_inj : Function.Injective (embed K I) := IsFractionRing.injective _ _

open PowerSeries

def translate (v : I → RF K I) : MvPolynomial I K →+* PowerSeries (RF K I) :=
  eval₂Hom (PowerSeries.C.comp (val K I))
    (fun i => PowerSeries.C (input K i) + PowerSeries.C (v i) * PowerSeries.X)

theorem translate_zero (v : I → RF K I) :
    PowerSeries.constantCoeff.comp (translate v) = embed K I := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [translate,val]
  · intro i
    simp [translate,input]

theorem translate_unit (v : I → RF K I) (q : (MvPolynomial I K)⁰) :
    IsUnit (translate v q.val) := by
  rw [PowerSeries.isUnit_iff_constantCoeff,← RingHom.comp_apply,translate_zero]
  exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ embed_inj).mpr (nonZeroDivisors.ne_zero q.property))

def series (v : I → RF K I) : RF K I →+* PowerSeries (RF K I) :=
  IsLocalization.lift (translate_unit v)

theorem series_embed (v : I → RF K I) (p : MvPolynomial I K) :
    series v (embed K I p) = translate v p := IsLocalization.lift_eq _ _

theorem series_zero (v : I → RF K I) (x : RF K I) :
    PowerSeries.constantCoeff (series v x) = x := by
  have h : PowerSeries.constantCoeff.comp (series v) = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (MvPolynomial I K)⁰
    apply RingHom.ext
    intro p
    change PowerSeries.constantCoeff (series v (embed K I p)) = embed K I p
    rw [series_embed,← RingHom.comp_apply,translate_zero]
  exact DFunLike.congr_fun h x

@[simp] theorem series_val (v : I → RF K I) (a : K) :
    series v (val K I a) = PowerSeries.C (val K I a) := by
  change series v (embed K I _) = _
  rw [series_embed]
  simp [translate]

@[simp] theorem series_input (v : I → RF K I) (i : I) :
    series v (input K i) = PowerSeries.C (input K i) + PowerSeries.C (v i) * PowerSeries.X := by
  unfold input
  rw [series_embed]
  simp [translate,input]

def part (n : ℕ) (x : RF K I) (v : I → RF K I) := PowerSeries.coeff n (series v x)

@[simp] theorem part_zero (x : RF K I) (v) : part 0 x v = x := by
  rw [part,PowerSeries.coeff_zero_eq_constantCoeff,series_zero]

@[simp] theorem part_val (n : ℕ) (a : K) (v : I → RF K I) :
    part n (val K I a) v = if n = 0 then val K I a else 0 := by
  simp [part,PowerSeries.coeff_C]

@[simp] theorem part_input (n : ℕ) (i : I) (v : I → RF K I) :
    part n (input K i) v = (if n = 0 then input K i else 0) + (if n = 1 then v i else 0) := by
  simp [part,PowerSeries.coeff_C,PowerSeries.coeff_C_mul,PowerSeries.coeff_X,mul_ite]

@[simp] theorem part_add (n : ℕ) (x y : RF K I) (v) :
    part n (x+y) v = part n x v + part n y v := by simp [part]

@[simp] theorem part_lin (n : ℕ) (a : K) (x : RF K I) (v) :
    part n (val K I a * x) v = val K I a * part n x v := by simp [part,PowerSeries.coeff_C_mul]

theorem part_mul (n : ℕ) (x y : RF K I) (v) :
    part n (x*y) v = ∑ i ∈ Finset.range (n+1), part i x v * part (n-i) y v := by
  rw [part,map_mul,PowerSeries.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => part i x v * part j y v) n

theorem part1 (x y : RF K I) (v) :
    part 1 (x*y) v = x * part 1 y v + part 1 x v * y := by
  norm_num [part_mul,Finset.sum_range_succ]

theorem part2 (x y : RF K I) (v) :
    part 2 (x*y) v = x * part 2 y v + part 1 x v * part 1 y v + part 2 x v * y := by
  norm_num [part_mul,Finset.sum_range_succ]

theorem part3 (x y : RF K I) (v) :
    part 3 (x*y) v = x * part 3 y v + part 1 x v * part 2 y v + part 2 x v * part 1 y v + part 3 x v * y := by
  norm_num [part_mul,Finset.sum_range_succ]

theorem part4 (x y : RF K I) (v) :
    part 4 (x*y) v = x * part 4 y v + part 1 x v * part 3 y v + part 2 x v * part 2 y v + part 3 x v * part 1 y v + part 4 x v * y := by
  norm_num [part_mul,Finset.sum_range_succ]

end Circuit
end PrimeBounds
