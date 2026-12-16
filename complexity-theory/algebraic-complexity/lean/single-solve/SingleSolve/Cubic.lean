import OAI.LinearAlgebra.MatrixMultiplication.Tensor.ComplexTensor
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Ring.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

open OAI.MatrixMultiplication.Foundation TrivSqZeroExt
noncomputable section
namespace SingleSolve
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
variable {F I : Type} [Field F]
abbrev D (F : Type) := DualNumber (DualNumber (DualNumber F))
abbrev dualCR (R : Type) [CommRing R] : CommRing (DualNumber R) := inferInstance
instance dCR (F : Type) [Field F] : CommRing (D F) := dualCR (DualNumber (DualNumber F))
abbrev V (F I : Type) := I → I → I → D F

def pair {R : Type} (a b : R) : DualNumber R := ⟨a,b⟩
@[simp] lemma pf {R : Type} (a b : R) : (pair a b).fst = a := rfl
@[simp] lemma ps {R : Type} (a b : R) : (pair a b).snd = b := rfl
@[simp] lemma ds {R : Type} [CommRing R] (a b : DualNumber R) :
    (a*b).snd = a.fst*b.snd + a.snd*b.fst := rfl
def inc (F : Type) [Field F] : F →+* D F :=
  (inlHom _ _).comp ((inlHom _ _).comp (inlHom _ _))
def jet (a b c d : F) : D F := pair (pair (pair a b) (pair c 0)) (pair (pair d 0) 0)
def ct (a : F) : V F I := fun _ _ _ => jet a 0 0 0
def Lin (v : V F I) : Prop :=
  ∃ a b c : I → F, ∀ x y z, v x y z = jet 0 (a x) (b y) (c z)
def Aff (v : V F I) : Prop := ∃ a : F, ∃ l, Lin l ∧ v = ct a + l
def top (v : V F I) : Tensor F I I I := fun x y z => (v x y z).snd.snd.snd

variable {a b c d v w : V F I}

theorem ct_eq (k : F) (x y z : I) : ct k x y z = inc F k := rfl
theorem ct_mul (k l : F) : ct (I := I) k * ct l = ct (k*l) := by
  funext x y z
  simp only [Pi.mul_apply, ct_eq, map_mul]

theorem lin_zero : Lin (0 : V F I) := ⟨0,0,0,fun _ _ _ => rfl⟩
theorem lin_add (h : Lin v) (g : Lin w) : Lin (v+w) := by
  obtain ⟨p,q,r,h⟩ := h
  obtain ⟨s,t,u,g⟩ := g
  refine ⟨p+s,q+t,r+u,fun x y z => ?_⟩
  simp only [Pi.add_apply,h,g]
  ext <;> simp [jet]
theorem lin_neg (h : Lin v) : Lin (-v) := by
  obtain ⟨p,q,r,h⟩ := h
  refine ⟨-p,-q,-r,fun x y z => ?_⟩
  simp only [Pi.neg_apply,h]
  ext <;> simp [jet]
theorem lin_mul (k : F) (h : Lin v) : Lin (ct k * v) := by
  obtain ⟨p,q,r,h⟩ := h
  refine ⟨fun x => k*p x,fun y => k*q y,fun z => k*r z,fun x y z => ?_⟩
  simp only [Pi.mul_apply,h]
  ext <;> simp [ct,jet, mul_comm]

theorem aff_ct (k : F) : Aff (ct (I := I) k) := ⟨k,0,lin_zero,(add_zero _).symm⟩
theorem aff_zero : Aff (0 : V F I) := aff_ct (0 : F)
theorem aff_add (h : Aff v) (g : Aff w) : Aff (v+w) := by
  obtain ⟨k,p,h,rfl⟩ := h
  obtain ⟨l,q,g,rfl⟩ := g
  refine ⟨k+l,p+q,lin_add h g,?_⟩
  rw [add_add_add_comm]
  congr 1
  funext x y z
  simp only [Pi.add_apply,ct_eq,map_add]
theorem aff_neg (h : Aff v) : Aff (-v) := by
  obtain ⟨k,p,h,rfl⟩ := h
  refine ⟨-k,-p,lin_neg h,?_⟩
  rw [neg_add]
  congr 1
  funext x y z
  simp only [Pi.neg_apply,ct_eq,map_neg]
theorem aff_mul (k : F) (h : Aff v) : Aff (ct k * v) := by
  obtain ⟨l,q,g,rfl⟩ := h
  exact ⟨k*l,_,lin_mul k g,by rw [mul_add,ct_mul]⟩

theorem trunc4 (ha : Lin a) (hb : Lin b) (hc : Lin c) (hd : Lin d) :
    a*b*(c*d) = 0 := by
  obtain ⟨_,_,_,ha⟩ := ha
  obtain ⟨_,_,_,hb⟩ := hb
  obtain ⟨_,_,_,hc⟩ := hc
  obtain ⟨_,_,_,hd⟩ := hd
  funext x y z
  simp only [Pi.mul_apply,ha,hb,hc,hd, Pi.zero_apply]
  ext <;> simp [jet]

theorem rank_add {A B : Tensor F I I I} {m n : ℕ}
    (ha : A.RankAtMost m) (hb : B.RankAtMost n) : (A+B).RankAtMost (m+n) := by
  obtain ⟨p,q,r,rfl⟩ := ha
  obtain ⟨s,t,u,rfl⟩ := hb
  have h := Tensor.rankAtMost_sum_rankOne (Sum.elim p s) (Sum.elim q t) (Sum.elim r u)
  simpa [Fintype.sum_sum_type, Pi.add_def] using h

theorem rank_six (ha : Lin a) (hb : Lin b) (hc : Aff c) :
    (top (a*b*c)).RankAtMost 6 := by
  obtain ⟨p,q,r,ha⟩ := ha
  obtain ⟨s,t,u,hb⟩ := hb
  obtain ⟨k,l,⟨e,f,g,hl⟩,rfl⟩ := hc
  refine ⟨![p,p,s,s,e,e], ![t,f,q,f,q,t], ![g,u,g,r,u,r],?_⟩
  funext x y z
  simp [top,ha,hb,hl,ct,jet, Fin.sum_univ_succ, Tensor.rankOne]
  ring
theorem top_aff (h : Aff v) : top v = 0 := by
  obtain ⟨k,l,⟨_,_,_,hl⟩,rfl⟩ := h
  funext x y z
  simp [top,hl,ct,jet]

structure Gen (F I : Type) [Field F] where
  l : V F I
  r : V F I
  hl : Lin l
  hr : Lin r

def Span : List (Gen F I) → V F I → Prop
  | [], v => v = 0
  | g::gs, v => ∃ u w, Aff u ∧ Span gs w ∧ v = g.l*g.r*u + w

variable {G : List (Gen F I)}
theorem sp_zero (G : List (Gen F I)) : Span G 0 := by
  induction G with
  | nil => rfl
  | cons g gs ih => exact ⟨0,0,aff_zero,ih,by simp⟩
theorem sp_add (h : Span G v) (k : Span G w) : Span G (v+w) := by
  induction G generalizing v w with
  | nil => simp [Span] at *; simp [*]
  | cons g gs ih =>
    obtain ⟨p,r,hp,hr,rfl⟩ := h
    obtain ⟨q,s,hq,hs,rfl⟩ := k
    exact ⟨p+q,r+s,aff_add hp hq,ih hr hs,by ring⟩
theorem sp_neg (h : Span G v) : Span G (-v) := by
  induction G generalizing v with
  | nil => simp [Span] at *; simp [*]
  | cons g gs ih =>
    obtain ⟨p,r,hp,hr,rfl⟩ := h
    exact ⟨-p,-r,aff_neg hp,ih hr,by ring⟩
theorem sp_mul (h : Span G v) (k : Aff w) : Span G (v*w) := by
  induction G generalizing v with
  | nil => simp [Span] at *; simp [*]
  | cons g gs ih =>
    obtain ⟨p,r,hp,hr,rfl⟩ := h
    obtain ⟨j,x,hx,rfl⟩ := hp
    obtain ⟨i,y,hy,rfl⟩ := k
    refine ⟨ct j * (ct i + y) + ct i * x,_,aff_add (aff_mul j ⟨i,y,hy,rfl⟩)
      (aff_mul i ⟨0,x,hx,(zero_add x).symm⟩),ih hr,?_⟩
    linear_combination trunc4 g.hl g.hr hx hy

theorem sp_kill (h : Span G v) (hc : Lin c) (hd : Lin d) : v*(c*d) = 0 := by
  induction G generalizing v with
  | nil => rw [show v = 0 from h, zero_mul]
  | cons g gs ih =>
    obtain ⟨p,r,_,hr,rfl⟩ := h
    rw [add_mul,ih hr,add_zero,mul_right_comm, trunc4 g.hl g.hr hc hd,zero_mul]

theorem sp_sq {H : List (Gen F I)} (h : Span G v) (k : Span H w) : v*w = 0 := by
  induction H generalizing w with
  | nil => rw [show w = 0 from k, mul_zero]
  | cons g gs ih =>
    obtain ⟨p,r,_,hr,rfl⟩ := k
    rw [mul_add,ih hr,add_zero,← mul_assoc,sp_kill h g.hl g.hr,zero_mul]

def Fits (G : List (Gen F I)) (v : V F I) : Prop := ∃ p r, Aff p ∧ Span G r ∧ v = p+r

theorem fits_aff (h : Aff v) : Fits G v := ⟨v,0,h,sp_zero _,(add_zero _).symm⟩
theorem fits_push (g : Gen F I) (h : Fits G v) : Fits (g::G) v := by
  obtain ⟨p,r,hp,hr,rfl⟩ := h
  exact ⟨p,r,hp,⟨0,r,aff_zero,hr,by simp⟩,rfl⟩
theorem fits_add (h : Fits G v) (k : Fits G w) : Fits G (v+w) := by
  obtain ⟨p,r,hp,hr,rfl⟩ := h
  obtain ⟨q,s,hq,hs,rfl⟩ := k
  exact ⟨p+q,r+s,aff_add hp hq,sp_add hr hs,by ring⟩
theorem fits_neg (h : Fits G v) : Fits G (-v) := by
  obtain ⟨p,r,hp,hr,rfl⟩ := h
  exact ⟨-p,-r,aff_neg hp,sp_neg hr,by ring⟩
theorem fits_mul (h : Fits G v) (k : Fits G w) : ∃ g, Fits (g::G) (v*w) := by
  obtain ⟨p,r,hp,hr,rfl⟩ := h
  obtain ⟨q,s,hq,hs,rfl⟩ := k
  obtain ⟨i,x,hx,rfl⟩ := hp
  obtain ⟨j,y,hy,rfl⟩ := hq
  refine ⟨⟨x,y,hx,hy⟩,_,_,aff_add (aff_mul i ⟨j,y,hy,rfl⟩)
    (aff_mul j ⟨0,x,hx,(zero_add x).symm⟩),⟨1,_,aff_ct 1,
      sp_add (sp_mul hr ⟨j,y,hy,rfl⟩) (sp_mul hs ⟨i,x,hx,rfl⟩),rfl⟩,?_⟩
  dsimp
  linear_combination sp_sq hr hs

theorem top_add : top (v+w) = top v + top w := rfl
theorem rank_span (h : Span G v) : (top v).RankAtMost (6*G.length) := by
  induction G generalizing v with
  | nil =>
    rw [show v = 0 from h]
    exact ⟨0,0,0,by funext x y z; simp [top]⟩
  | cons g gs ih =>
    obtain ⟨p,r,hp,hr,rfl⟩ := h
    rw [top_add,List.length_cons, mul_add,mul_one,Nat.add_comm (6 * gs.length)]
    exact rank_add (rank_six g.hl g.hr hp) (ih hr)

theorem rank_fits (h : Fits G v) : (top v).RankAtMost (6*G.length) := by
  obtain ⟨p,r,hp,hr,rfl⟩ := h
  rw [top_add,top_aff hp,zero_add]
  exact rank_span hr
end SingleSolve
