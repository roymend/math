import SingleSolve.Block
namespace SingleSolve
open OAI.LinearAlgebra.SpectralBooks OAI.MatrixMultiplication.Foundation
open TrivSqZeroExt Polynomial
noncomputable section
variable {F : Type} [Field F] {n m : ℕ}
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 4096

def proj (F : Type) [Field F] : D F →+ F where
  toFun x := x.snd.snd.snd
  map_add' _ _ := rfl
  map_zero' := rfl

lemma incJet (v : F) : inc F v = jet v 0 0 0 := rfl
lemma proj_left (v : F) (w : D F) : proj F (inc F v * w) = v * proj F w := by
  rw [incJet]
  change (jet _ _ _ _ * w).snd.snd.snd = v*w.snd.snd.snd
  simp [jet]

def pp (p : Polynomial (D F)) : Polynomial F :=
  ∑ i ∈ Finset.range (p.natDegree+1), C (proj F (p.coeff i)) * X^i
lemma eval_pp (p : Polynomial (D F)) (t : F) :
    eval t (pp p) = proj F (eval (inc F t) p) := by
  unfold pp
  rw [eval_finsetSum,eval_eq_sum_range (p := p),map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm (p.coeff i),← map_pow,proj_left,eval_mul,eval_pow,eval_C,eval_X,mul_comm]

def epsA (F : Type) [Field F] := jet (0:F) 1 0 0
def epsB (F : Type) [Field F] := jet (0:F) 0 1 0
def epsC (v : F) := jet (0:F) 0 0 v
def high (v : F) : D F := pair 0 (pair 0 (pair 0 v))

lemma eps_prod (v : F) : epsC v * epsA F * epsB F = high v := by
  ext <;> simp [high,epsA,epsB,epsC,jet]

lemma high_pow (v : F) (k : ℕ) : (1 + high v)^k = 1 + high ((k:F)*v) := by
  induction k with
  | zero => ext <;> simp [high]
  | succ k ih =>
    rw [pow_succ,ih]
    ext <;> simp [high]
    ring

def res (d : Blocks m n) (a : Fin n →₀ ℕ) (z : Idx m) (F : Type) [Field F] :=
  ((a (d.c z.1) : F))⁻¹

lemma piv_prod (i j : Fin n) (a : Fin n →₀ ℕ) (r : D F) :
    (∏ k, piv i j r k ^ a k) = if i=j then (1+r)^a i else 1 := by
  rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ i)]
  · by_cases e : i=j <;> simp [piv,e]
  intro k _ e
  simp [piv,e]

lemma recover [CharZero F] (d : Blocks m n) (a : Fin n →₀ ℕ) (ha : ∀ i, a i ≠ 0)
    (x y z : Idx m) :
    proj F (∏ k, piv (d.c z.1) (d.c y.2)
      (path x y z (epsA F) (epsB F) (epsC (res d a z F))) k ^ a k) =
      matrixTensor F m m m x y z := by
  rw [piv_prod]
  have hn : (a (d.c z.1) : F) ≠ 0 := Nat.cast_ne_zero.mpr (ha _)
  simp only [path,eps_prod,d.ic.eq_iff,res,matrixTensor,Tensor.matrixCoefficients]
  have h1 : proj F 1 = 0 := rfl
  have h2 (u : F) : proj F (high u) = u := rfl
  split_ifs <;> simp [high_pow,mul_inv_cancel₀ hn,h1,h2] <;> grind
end
end SingleSolve
