import SingleSolve.Flag
import SingleSolve.Extraction

namespace SingleSolve
open Matrix OAI.MatrixMultiplication.Foundation
noncomputable section
variable {F R : Type} [Field F] [CommRing R] {n m : ℕ}
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 4096

structure Blocks (m n : ℕ) where
  a : Fin m → Fin n
  b : Fin m → Fin n
  c : Fin m → Fin n
  ia : Function.Injective a
  ib : Function.Injective b
  ic : Function.Injective c
  ab : ∀ i j, a i < b j
  bc : ∀ i j, b i < c j
  ac : ∀ i j, a i < c j

def blocks (h : 3*m ≤ n) : Blocks m n where
  a i := ⟨i,by omega⟩
  b i := ⟨m+i.val,by omega⟩
  c i := ⟨2*m+i.val,by omega⟩
  ia := by intro i j e; simp at e; omega
  ib := by intro i j e; simp at e; omega
  ic := by intro i j e; simp at e; omega
  ab := by intro i j; simp; omega
  bc := by intro i j; simp; omega
  ac := by intro i j; simp; omega

lemma low_one {i j : Fin n} (h : j < i) (r : R) (u v : Fin n) (e : u ≤ v) :
    single i j r u v = 0 := single_apply_of_ne i j r u v (by rintro ⟨rfl,rfl⟩; omega)
lemma up_one {i j : Fin n} (h : i < j) (r : R) (u v : Fin n) (e : v ≤ u) :
    single i j r u v = 0 := single_apply_of_ne i j r u v (by rintro ⟨rfl,rfl⟩; omega)

def piv (i j : Fin n) (r : R) : Fin n → R := fun k => if i=j ∧ k=i then 1+r else 1

lemma distribute (L U Y : Mat R (Fin n)) (i j : Fin n) (r : R)
    (hl : Low L) (hu : Up U) (e : L * U = Y - single i j r)
    (el : L * single i j r = single i j r) (eu : single i j r * U = single i j r) :
    ∃ L' U', Low L' ∧ Up U' ∧ L' * diagonal (piv i j r) * U' = Y := by
  rcases lt_trichotomy i j with h|h|h
  · refine ⟨L,U+single i j r,hl,fun u v f => ?_,?_⟩
    · rw [Matrix.add_apply,hu u v f,up_one h _ _ _ f,add_zero]
    · rw [show piv i j r = fun _ => 1 by funext k; simp [piv,h.ne],diagonal_one,mul_one,mul_add,e,el,sub_add_cancel]
  · subst j
    have ed : diagonal (piv i i r) = 1 + single i i r := by
      ext u v
      simp [piv,diagonal_apply,one_apply,single_apply]
      split_ifs <;> grind
    exact ⟨L,U,hl,hu,by rw [ed,mul_add,mul_one,el,add_mul,eu,e,sub_add_cancel]⟩
  · refine ⟨L + single i j r,U,fun u v f => ?_,hu,?_⟩
    · rw [Matrix.add_apply,hl u v f,low_one h _ _ _ f,add_zero]
    · rw [show piv i j r = fun _ => 1 by funext k; simp [piv,h.ne'],diagonal_one,mul_one,add_mul,e,eu,sub_add_cancel]

def test (d : Blocks m n) (x y z : Idx m) (u v w : R) : Mat R (Fin n) :=
  1 + single (d.a x.1) (d.b x.2) u + single (d.b y.1) (d.c y.2) v +
    single (d.c z.1) (d.a z.2) w

def path (x y z : Idx m) (u v w : R) := if z.2=x.1 ∧ x.2=y.1 then w*u*v else 0

lemma test_ldu (d : Blocks m n) (x y z : Idx m) (u v w : R) :
    ∃ L U, Low L ∧ Up U ∧
      L * diagonal (piv (d.c z.1) (d.c y.2) (path x y z u v w)) * U = test d x y z u v w := by
  let X : Mat R (Fin n) := single (d.a x.1) (d.b x.2) u
  let B : Mat R (Fin n) := single (d.b y.1) (d.c y.2) v
  let Z : Mat R (Fin n) := single (d.c z.1) (d.a z.2) w
  let T : Mat R (Fin n) := single (d.c z.1) (d.c y.2) (path x y z u v w)
  have xx : X * X = 0 := single_mul_single_of_ne _ _ _ _ (d.ab _ _).ne' _
  have zb : Z * B = 0 := single_mul_single_of_ne _ _ _ _ (d.ab _ _).ne _
  have zt : Z * T = 0 := single_mul_single_of_ne _ _ _ _ (d.ac _ _).ne _
  have xt : X * T = 0 := single_mul_single_of_ne _ _ _ _ (d.bc _ _).ne _
  have tx : T * X = 0 := single_mul_single_of_ne _ _ _ _ (d.ac _ _).ne' _
  have tb : T * B = 0 := single_mul_single_of_ne _ _ _ _ (d.bc _ _).ne' _
  have tri : Z*X*B = T := by
    unfold Z X B T path
    by_cases e : z.2=x.1
    · rw [e,single_mul_single_same]
      by_cases f : x.2=y.1
      · rw [f,single_mul_single_same]; simp
      rw [single_mul_single_of_ne _ _ _ _ (fun h => f (d.ib h))]
      simp [f]
    rw [single_mul_single_of_ne _ _ _ _ (fun h => e (d.ia h))]
    simp [e]
  apply distribute (1+Z-Z*X) (1+X+B)
  · intro i j f
    rw [Matrix.sub_apply,Matrix.add_apply]
    have hz : Z i j = 0 := low_one (d.ac _ _) w i j f
    rw [hz,add_zero]
    suffices (Z*X) i j = 0 by rw [this,sub_zero]
    unfold Z X
    by_cases e : z.2=x.1
    · rw [e,single_mul_single_same]; exact low_one (d.bc _ _) _ i j f
    rw [single_mul_single_of_ne _ _ _ _ (fun h => e (d.ia h))]
    rfl
  · intro i j f
    rw [Matrix.add_apply,Matrix.add_apply,show X i j = 0 from up_one (d.ab _ _) _ _ _ f,
      show B i j = 0 from up_one (d.bc _ _) _ _ _ f,add_zero,add_zero]
  · change _ = 1+X+B+Z-T
    rw [sub_mul,add_mul,one_mul,mul_add,mul_add Z, mul_one,zb,
      mul_add (Z*X),mul_add (Z*X),mul_one,tri,mul_assoc Z X X,xx,mul_zero]
    abel
  · change (1+Z-Z*X)*T = T
    rw [sub_mul,add_mul,one_mul,zt,mul_assoc,xt,mul_zero,add_zero,sub_zero]
  · change T*(1+X+B) = T
    rw [mul_add,mul_add,mul_one,tx,tb,add_zero,add_zero]
end
end SingleSolve
