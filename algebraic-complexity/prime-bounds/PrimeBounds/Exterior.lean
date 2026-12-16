import PrimeBounds.Arrays
/-!
# Exterior multiplication and contraction in characteristic two

Basis states are subsets of the alphabet. All signs are positive.
The first basis index is the incoming state of a matrix.
-/
noncomputable section
open OAI.MatrixMultiplication OAI.LinearAlgebra.SpectralBooks
open SiteTensor Filter
open scoped Classical BigOperators
namespace PrimeBounds
variable {K X A B I : Type} [Field K] [MetricSpace X]
variable {P : SpectralPlacementPrices K X}

namespace Twist


def L (i : A) (h o : Finset A) : K := if i ∈ h then 0 else ind (insert i h) o
def D (j : A) (h o : Finset A) : K := if j ∈ h then ind (h.erase j) o else 0

variable [Fintype A]

def LD (i j : A) (h o : Finset A) : K := ∑ w, L i h w * D j w o
def DL (i j : A) (h o : Finset A) : K := ∑ w, D j h w * L i w o

theorem exterior [CharP K 2] (i j : A) (h o : Finset A) :
    LD i j h o + DL i j h o = ind (K:=K) i j * ind h o := by
  have h₁ : LD i j h o = if i ∈ h then (0:K) else D j (insert i h) o := by
    by_cases hi : i ∈ h <;> simp [LD,L,hi,ind,ite_mul]
  have h₂ : DL i j h o = if j ∈ h then L i (h.erase j) o else (0:K) := by
    by_cases hj : j ∈ h <;> simp [DL,D,hj,ind,ite_mul]
  rw [h₁,h₂]
  by_cases e : j = i
  · subst j
    by_cases hi : i ∈ h <;> simp [D,L,hi]
  have er : (insert i h).erase j = insert i (h.erase j) := by
    ext x
    simp only [Finset.mem_erase,Finset.mem_insert]
    grind
  by_cases hi : i ∈ h <;> by_cases hj : j ∈ h <;>
    simp [D,L,hi,hj,er,ind,e,Ne.symm e]
  split <;> simp [CharTwo.add_self_eq_zero]

def flip (U : Four A → K) (a : Four A) : K := U (a.2.1,a.1,a.2.2)
def polar (U : Four A → K) : Four A → K := U + flip U
abbrev Extended (A : Type) := Four A × Finset A × Finset A

def first (U : Four A → K) (x : Extended A) : K :=
  ∑ j, U (x.1.1,j,x.1.2.2) * LD x.1.2.1 j x.2.1 x.2.2
def second (U : Four A → K) (x : Extended A) : K :=
  ∑ j, U (j,x.1.1,x.1.2.2) * DL x.1.2.1 j x.2.1 x.2.2
def repair (V : Four A → K) (x : Extended A) : K :=
  ∑ j, V (x.1.1,j,x.1.2.2) * DL x.1.2.1 j x.2.1 x.2.2

theorem switch_id [CharP K 2] (U : Four A → K) :
    (fun x : Extended A => U x.1 * wire x.2) =
      first U + second U + repair (polar U) := by
  funext x
  rcases x with ⟨⟨k,i,y,z⟩,h,o⟩
  simp only [Pi.add_apply,first,second,repair,polar,flip,← Finset.sum_add_distrib]
  have e (j : A) : U (k,j,y,z) * LD i j h o + U (j,k,y,z) * DL i j h o +
      (U (k,j,y,z) + U (j,k,y,z)) * DL i j h o =
      U (k,j,y,z) * (ind i j * ind h o) := by
    rw [← exterior,add_mul,mul_add,add_assoc,add_left_comm (U (j,k,y,z) * _),
      CharTwo.add_self_eq_zero,add_zero]
  simp only [e,wire,ind,ite_mul,mul_ite,one_mul,zero_mul,mul_zero]
  simp

end Twist
end PrimeBounds
