import PrimeBounds.Kernel
import OAI.LinearAlgebra.SpectralBooks.JointConvexity
/-! # Prices of arrays with two to four indices -/
noncomputable section
open OAI.MatrixMultiplication OAI.LinearAlgebra.SpectralBooks
open SiteTensor Filter
open scoped Classical BigOperators
namespace PrimeBounds
variable {K X A B I : Type} [Field K] [MetricSpace X]
variable {P : SpectralPlacementPrices K X}


def Half (x y z : X) : Prop := 2 * dist y x = dist x z ∧ 2 * dist y z = dist x z

theorem Half.fixed (x : X) : Half x x x := by simp [Half]
theorem Half.flip {x y z : X} (h : Half x y z) : Half z y x := by
  rw [Half,dist_comm z x]
  exact And.symm h

theorem Cost.mid [Fintype I] (P : SpectralPlacementPrices K X)
    (T : Raw.{0} I K) (x y z : I → X) (h : ∀ i, Half (x i) (y i) (z i)) :
    P.price T y ≤ (P.price T x + P.price T z) / 2 := by
  let f : I → Bool := fun _ => false
  let g : I → Bool := fun _ => true
  let μ (a : I → Bool) := (if a = f then (1:ℝ)/2 else 0) + (if a = g then 1/2 else 0)
  refine (P.joint_convexity T x y z (fun _ => 1/2) (by intro i; norm_num)
    (fun i => by linarith [(h i).1]) (fun i => by linarith [(h i).2])
    μ (by intro i; unfold μ; split_ifs <;> norm_num) ?_ ?_).trans ?_
  · simp [μ,Finset.sum_add_distrib]
    norm_num
  · intro i
    have e (a : I → Bool) : (if a i then μ a else 0) = if a = g then 1/2 else 0 := by
      by_cases ha : a = g
      · subst a
        have ne : g ≠ f := fun w => Bool.noConfusion (congrFun w i)
        simp [μ,ne,show g i = true from rfl]
      by_cases hb : a = f
      · subst a
        simp [ha,show f i = false from rfl]
      simp [μ,ha,hb]
    simp [e]
  · simp only [μ,add_mul,ite_mul,zero_mul,Finset.sum_add_distrib,Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, f, g, Bool.false_eq_true, ite_false]
    linarith

abbrev Three (A : Type) := A × A × A
abbrev Four (A : Type) := A × A × A × A
def twoIx : A × A ≃ (Fin 2 → A) where
  toFun a := ![a.1,a.2]
  invFun x := (x 0,x 1)
  left_inv _ := rfl
  right_inv x := by funext i; fin_cases i <;> rfl
def threeIx : Three A ≃ (Fin 3 → A) where
  toFun a := ![a.1,a.2.1,a.2.2]
  invFun x := (x 0,x 1,x 2)
  left_inv _ := rfl
  right_inv x := by funext i; fin_cases i <;> rfl
def fourIx : Four A ≃ (Fin 4 → A) where
  toFun a := ![a.1,a.2.1,a.2.2.1,a.2.2.2]
  invFun x := (x 0,x 1,x 2,x 3)
  left_inv _ := rfl
  right_inv x := by funext i; fin_cases i <;> rfl

def v₂ (x y : X) : View X (A × A) :=
  fun s a b => (x = s → a.1 = b.1) ∧ (y = s → a.2 = b.2)
def v₃ (x y z : X) : View X (Three A) :=
  fun s a b => (x = s → a.1 = b.1) ∧ (y = s → a.2.1 = b.2.1) ∧ (z = s → a.2.2 = b.2.2)
def v₄ (p q y z : X) : View X (Four A) :=
  fun s a b => (p = s → a.1 = b.1) ∧ (q = s → a.2.1 = b.2.1) ∧
    (y = s → a.2.2.1 = b.2.2.1) ∧ (z = s → a.2.2.2 = b.2.2.2)

def ind (i j : A) : K := if i = j then 1 else 0
@[simp] theorem ind_same (i : A) : ind (K:=K) i i = 1 := ite_eq_left rfl
theorem ind_symm (i j : A) : ind (K:=K) i j = ind j i := by simp [ind,eq_comm]
def wire (a : A × A) : K := ind a.1 a.2
theorem wire_ne [Nonempty A] : (wire : A × A → K) ≠ 0 := by
  intro h
  let x := Classical.arbitrary A
  exact one_ne_zero ((ind_same x).symm.trans (congrFun h (x,x)))

variable (P : SpectralPlacementPrices K X) [Fintype A]
def fee (A : Type) [Fintype A] : ℝ := Real.logb 2 (Fintype.card A)
theorem fee_nonneg (A : Type) [Fintype A] [Nonempty A] : 0 ≤ fee A :=
  Real.logb_nonneg (by norm_num) (by exact_mod_cast Fintype.card_pos)

theorem wireTable (x y : X) (A : Type) [Fintype A] [Nonempty A] :
    Table P (v₂ x y) (wire : A × A → K) (dist x y * fee A) := by
  have ht := table P ![x,y] (twoIx (A:=A)) (wire : A × A → K)
  have he : (fun t => (wire (twoIx.symm t) : K)) = (Raw.diagonal (Fin 2) K A).coeff := by
    funext t
    rw [Raw.diagonal_coeff_at (1 : Fin 2)]
    change ind (t 0) (t 1) = _
    simp [ind,Fin.forall_fin_succ]
  rw [he] at ht
  change Table P (Visible ![x,y] twoIx) (wire : A × A → K)
    (P.price (Raw.diagonal (Fin 2) K A) ![x,y]) at ht
  rw [Cost.diagonal,← P.price_binaryDiagonal_eq,P.wire] at ht
  exact ht.as (by intro s a b; simp [Visible,v₂,twoIx,Fin.forall_fin_succ]; rfl) (fun _ => rfl)

def h₃ (T : Three A → K) (x y z : X) :=
  P.price ⟨fun _ : Fin 3 => A,inferInstance,fun t => T (threeIx.symm t)⟩ ![x,y,z]
def h₄ (T : Four A → K) (p q y z : X) :=
  P.price ⟨fun _ : Fin 4 => A,inferInstance,fun t => T (fourIx.symm t)⟩ ![p,q,y,z]
theorem table₃ (T : Three A → K) (x y z : X) : Table P (v₃ x y z) T (h₃ P T x y z) :=
  (table P ![x,y,z] threeIx T).as
    (by intro s a b; simp [Visible,v₃,threeIx,Fin.forall_fin_succ]; rfl) (fun _ => rfl)
theorem table₄ (T : Four A → K) (p q y z : X) : Table P (v₄ p q y z) T (h₄ P T p q y z) :=
  (table P ![p,q,y,z] fourIx T).as
    (by intro s a b; simp [Visible,v₄,fourIx,Fin.forall_fin_succ]; rfl) (fun _ => rfl)

theorem h₄_mid (T : Four A → K) {a b c d p q y z : X} (h : Half a p b) (k : Half c q d) :
    h₄ P T p q y z ≤ (h₄ P T a c y z + h₄ P T b d y z) / 2 := by
  apply Cost.mid
  intro i
  fin_cases i
  · exact h
  · exact k
  · exact Half.fixed _
  · exact Half.fixed _

end PrimeBounds
