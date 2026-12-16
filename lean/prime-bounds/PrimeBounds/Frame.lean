import PrimeBounds.Weighted
/-!
# Differentiating a generic frame

A change of frame acts on the middle matrix by a commutator.
We use the equation with the inverse cleared on the right.
-/
noncomputable section
open scoped Classical BigOperators
open MvPolynomial
namespace PrimeBounds
namespace Circuit
variable {K I F : Type} [Field K] [Field F]

namespace Solve
open Circuit

variable {N : Type} [Fintype N] [DecidableEq N]

namespace Flag


abbrev Ext (F N : Type) [Field F] := RF F (N × N)
abbrev Mat (F N : Type) [Field F] := Matrix N N (Ext F N)
def frame (F N : Type) [Field F] : Mat F N :=
  Matrix.of fun i j => input F (i,j)
def lift (m : Matrix N N F) : Mat F N := (val F (N × N)).mapMatrix m

theorem unit_det (F N : Type) [Field F] [Fintype N] [DecidableEq N] :
    IsUnit (frame F N).det := by
  let g : Matrix N N (MvPolynomial (N × N) F) := Matrix.of fun i j => MvPolynomial.X (i,j)
  let e := MvPolynomial.eval (fun x : N × N => (1 : Matrix N N F) x.1 x.2)
  have h : e.mapMatrix g = 1 := by ext; simp [e,g]
  have hg : g.det ≠ 0 := by
    intro he
    have hw := e.map_det g
    rw [he,map_zero,h,Matrix.det_one] at hw
    exact zero_ne_one hw
  change IsUnit ((embed F (N × N)).mapMatrix g).det
  rw [← RingHom.map_det]
  exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ embed_inj).mpr hg)

theorem inv_frame : (frame F N)⁻¹ * frame F N = 1 := Matrix.nonsing_inv_mul _ (unit_det ..)
theorem frame_inv : frame F N * (frame F N)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (unit_det ..)

def drive (m : Matrix N N F) (A : Mat F N) :=
  lift m * frame F N * A * (frame F N)⁻¹

theorem drive_frame (m : Matrix N N F) (A : Mat F N) :
    drive m A * frame F N = lift m * frame F N * A := by
  rw [drive,mul_assoc,inv_frame,mul_one]

def dir (S : Mat F N) (ij : N × N) := (frame F N * S) ij.1 ij.2
def der (S : Mat F N) (x : Ext F N) : Ext F N := part 1 x (dir S)
def dm (S A : Mat F N) : Mat F N := A.map (der S)

omit [DecidableEq N] in
@[simp] theorem dm_apply (S A : Mat F N) (i j : N) :
    dm S A i j = der S (A i j) := rfl

omit [DecidableEq N] in
@[simp] theorem der_zero (S : Mat F N) : der S 0 = 0 := by simp [der,part]

omit [DecidableEq N] in
@[simp] theorem der_const (S : Mat F N) (x : F) : der S (val F _ x) = 0 := by simp [der]

omit [DecidableEq N] in
theorem der_mul (S : Mat F N) (x y : Ext F N) :
    der S (x*y) = x * der S y + der S x * y := part1 ..

omit [DecidableEq N] in
theorem der_sum (S : Mat F N) {J : Type} [Fintype J] (f : J → Ext F N) :
    der S (∑ i, f i) = ∑ i, der S (f i) := by simp [der,part]

omit [DecidableEq N] in
theorem dm_mul (S A B : Mat F N) : dm S (A*B) = A * dm S B + dm S A * B := by
  ext
  simp [Matrix.mul_apply,der_sum,der_mul,Finset.sum_add_distrib]

theorem dm_lift (S : Mat F N) (m : Matrix N N F) : dm S (lift m) = 0 := by
  ext i j
  exact der_const S (m i j)

omit [DecidableEq N] in
theorem dm_frame (S : Mat F N) : dm S (frame F N) = frame F N * S := by
  ext i j
  change part 1 (input F (i,j)) (dir S) = _
  rw [part_input]
  simp [dir]

def shift (S A : Mat F N) : Mat F N := dm S A + S * A - A * S

theorem dm_drive (m : Matrix N N F) (S A : Mat F N) :
    dm S (drive m A) = drive m (shift S A) := by
  have h := congrArg (dm S) (drive_frame m A)
  rw [dm_mul,dm_mul,dm_mul,dm_frame,dm_lift,zero_mul,add_zero,← mul_assoc (drive m A),
    drive_frame] at h
  have h' : dm S (drive m A) * frame F N = drive m (shift S A) * frame F N := by
    rw [drive_frame,shift,mul_sub,mul_add]
    rw [← mul_assoc (lift m)] at h
    rw [← mul_assoc (lift m * frame F N) S A,← mul_assoc (lift m * frame F N) A S,← h]
    abel
  simpa only [mul_assoc,frame_inv,mul_one] using congrArg (· * (frame F N)⁻¹) h'

end Flag
end Solve
end Circuit
end PrimeBounds
