import SingleSolve.Padding
import Mathlib.RingTheory.Localization.Basic

namespace SingleSolve
open Matrix MvPolynomial
noncomputable section
variable {F K : Type} [Field F] [Field K] {n : ℕ}
set_option maxHeartbeats 1300000

abbrev ZP (n : ℕ) := P ℤ (Fin n)
def origin (R : Type) [CommRing R] (n : ℕ) : Vars (Fin n) → R :=
  Sum.elim (fun ij => (1 : Mat R (Fin n)) ij.1 ij.2) (fun _ => 0)
def den (n : ℕ) : Submonoid (ZP n) where
  carrier := {p | eval (origin ℤ n) p = 1}
  one_mem' := map_one _
  mul_mem' := by
    intro x y hx hy
    change eval (origin ℤ n) x = 1 at hx
    change eval (origin ℤ n) y = 1 at hy
    change eval (origin ℤ n) (x*y) = 1
    rw [map_mul,hx,hy,one_mul]

abbrev Universal (n : ℕ) := Localization (den n)
abbrev embed (n : ℕ) := algebraMap (ZP n) (Universal n)
lemma den_one (y : den n) : eval (origin ℤ n) y.val = 1 := y.property
lemma den_unit (y : den n) : IsUnit (eval (origin ℤ n) y.val) := by rw [den_one]; exact isUnit_one
def rho (n : ℕ) : Universal n →+* ℤ := IsLocalization.lift (den_unit (n := n))
lemma rho_embed (p : ZP n) : rho n (embed n p) = eval (origin ℤ n) p :=
  IsLocalization.lift_eq den_unit p

lemma rho_good (n : ℕ) : Good (rho n) := by
  intro x hx
  obtain ⟨⟨p,y⟩,e⟩ := IsLocalization.surj (den n) x
  change x * embed n y.val = embed n p at e
  have h : p ∈ den n := by
    change eval (origin ℤ n) p = 1
    rw [← rho_embed,← e,map_mul,hx,rho_embed,den_one,mul_one]
  have g : IsUnit (embed n p) := IsLocalization.map_units (Universal n) (⟨p,h⟩ : den n)
  rw [← e] at g
  exact (IsUnit.mul_iff.mp g).1

def uniVar (n : ℕ) (i : Vars (Fin n)) := embed n (X i)
def uniA (n : ℕ) : Mat (Universal n) (Fin n) := of fun i j => uniVar n (.inl (i,j))
def uniB (n : ℕ) : Mat (Universal n) (Fin n) := of fun i _ => uniVar n (.inr i)
def uniStart (n : ℕ) : Set (Universal n) :=
  Set.range (Int.castRingHom (Universal n)) ∪ Set.range (uniVar n)

def UniformSolve (n k : ℕ) : Prop :=
  ∃ T W, Plan (uniStart n) k T ∧ Ready T W ∧ uniA n * W = uniB n

theorem uniform_upper (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∃ k, UniformSolve n k ∧
      (k:ℝ) ≤ C * (n:ℝ)^(9/4+ε) := by
  obtain ⟨C,hc,h⟩ := fast_exists ε he
  refine ⟨(7*C+4)*2^(9/4+ε),by positivity,?_⟩
  intro n hn
  have ha : (rho n).mapMatrix (uniA n) = 1 := by
    apply Matrix.ext
    intro i j
    change rho n (embed n (X (.inl (i,j)))) = _
    rw [rho_embed,eval_X]
    rfl
  have hs : Consts (uniStart n) := fun z => .inl ⟨z,rfl⟩
  have hb : Ready (uniStart n) (uniB n) := fun i _ => .inr ⟨.inr i,rfl⟩
  obtain ⟨T,W,⟨k,r,hk⟩,hw,e⟩ := pad_solve (rho_good n) hc (by linarith : 2 ≤ 9/4+ε) h hn hs
    (A := uniA n) (fun i j => .inr ⟨.inl (i,j),rfl⟩) hb ha
  exact ⟨k,⟨T,W,r,hw,e⟩,hk⟩

lemma change_origin (p : ZP n) :
    eval (origin F n) (MvPolynomial.map (Int.castRingHom F) p) =
      Int.castRingHom F (eval (origin ℤ n) p) := by
  change ((eval (origin F n)).comp (MvPolynomial.map (Int.castRingHom F))) p =
    ((Int.castRingHom F).comp (eval (origin ℤ n))) p
  refine DFunLike.congr_fun ?_ p
  apply MvPolynomial.ringHom_ext
  · simp
  · rintro (⟨i,j⟩|i)
    · by_cases e : i=j <;> simp [origin,one_apply,e]
    · simp [origin]

lemma reduce_unit (f : P F (Fin n) →+* K) (inj : Function.Injective f) (y : den n) :
    IsUnit ((f.comp (MvPolynomial.map (Int.castRingHom F))) y.val) := by
  rw [isUnit_iff_ne_zero,RingHom.comp_apply]
  intro e
  rw [← map_zero f] at e
  have eq := change_origin (F := F) y.val
  rw [inj e,den_one,map_zero,map_one] at eq
  exact zero_ne_one eq

lemma correct_matrix (f : P F (Fin n) →+* K) (X : Mat K (Fin n))
    (h : f.mapMatrix (gen F (Fin n)) * X = of (fun i _ => f (rhs F (Fin n) i)))
    (i : Fin n) : Correct f i (X i i) := by
  let A := gen F (Fin n)
  have e := congrArg (fun W : Mat K (Fin n) => f.mapMatrix A.adjugate * W) h
  change f.mapMatrix A.adjugate * (f.mapMatrix A * X) =
    f.mapMatrix A.adjugate * of (fun i _ => f (rhs F (Fin n) i)) at e
  rw [← mul_assoc,← map_mul,adjugate_mul] at e
  have em : f.mapMatrix (A.det • (1 : Mat (P F (Fin n)) (Fin n))) =
      f A.det • (1 : Mat K (Fin n)) := by
    ext j k
    by_cases g : j=k <;> simp [RingHom.mapMatrix_apply,one_apply,g]
  rw [em,smul_mul_assoc,one_mul] at e
  have g := congrArg (fun W : Mat K (Fin n) => W i i) e
  unfold Correct num
  rw [mul_comm]
  simpa [Matrix.smul_apply,Matrix.mul_apply,RingHom.mapMatrix_apply,A] using g

def Solves (f : P F (Fin n) →+* K) (k : ℕ) : Prop :=
  ∃ T, Run (f '' inputs F (Fin n)) k T ∧ ∀ i, ∃ v ∈ T, Correct f i v

theorem specialize {k : ℕ} (h : UniformSolve n k)
    (f : P F (Fin n) →+* K) (inj : Function.Injective f) : Solves f k := by
  obtain ⟨T,W,r,hw,e⟩ := h
  let g : Universal n →+* K := IsLocalization.lift (reduce_unit f inj)
  have gx (i : Vars (Fin n)) : g (uniVar n i) = f (X i) := by
    unfold g uniVar embed
    rw [IsLocalization.lift_eq,RingHom.comp_apply,MvPolynomial.map_X]
  have src : ∀ x ∈ uniStart n, g x ∈ f '' inputs F (Fin n) := by
    rintro _ (⟨z,rfl⟩|⟨i,rfl⟩)
    · exact ⟨C (z:F),.inl ⟨_,rfl⟩,by simp⟩
    · exact ⟨X i,.inr ⟨_,rfl⟩,(gx i).symm⟩
  obtain ⟨B,p,hB⟩ := r.specialize g (Or.inl ⟨1,map_one _⟩) src
  have hA : g.mapMatrix (uniA n) = f.mapMatrix (gen F (Fin n)) := by
    apply Matrix.ext; intro i j; exact gx (.inl (i,j))
  have hb : g.mapMatrix (uniB n) = of (fun i _ => f (rhs F (Fin n) i)) := by
    apply Matrix.ext; intro i j; exact gx (.inr i)
  have eq := congrArg g.mapMatrix e
  rw [map_mul,hA,hb] at eq
  exact ⟨B,p,fun i => ⟨_,hB _ (hw i i),correct_matrix f (g.mapMatrix W) eq i⟩⟩
end
end SingleSolve
