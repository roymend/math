import SingleSolve.Operations
namespace SingleSolve
noncomputable section
open Matrix
variable {R : Type} [CommRing R] {n : ℕ} {S : Set R} {C t : ℝ}
set_option maxHeartbeats 1500000

lemma many_sub {J : Type} (A B : J → R) (hA : ∀ j, A j ∈ S) (hB : ∀ j, B j ∈ S)
    (s : Finset J) : ∃ T, Plan S s.card T ∧ ∀ j ∈ s, A j - B j ∈ T := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨S,by simp; exact .nil,by simp⟩
  | insert j s h ih =>
    obtain ⟨T,p,g⟩ := ih
    rw [Finset.card_insert_of_notMem h]
    refine ⟨_,p.sub (p.subset (hA j)) (p.subset (hB j)),?_⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl|e
    · exact .inl rfl
    · exact .inr (g _ e)

lemma minus {A B : Mat R (Fin n)} (ha : Ready S A) (hb : Ready S B) :
    ∃ T, Cost S ((n:ℝ)^2) T ∧ Ready T (A-B) := by
  obtain ⟨T,r,h⟩ := many_sub (fun ij : Fin n × Fin n => A ij.1 ij.2)
    (fun ij => B ij.1 ij.2) (fun _ => ha _ _) (fun _ => hb _ _) Finset.univ
  exact ⟨T,⟨_,r,by simp [sq]⟩,fun i j => h (i,j) (Finset.mem_univ _)⟩

def sol {J : Type} [Fintype J] (R₁ U V T : Mat R J) :=
  fromBlocks (R₁-U*(T*(0-V))) ((0-U)*T) (T*(0-V)) T

lemma schur {J : Type} [Fintype J] [DecidableEq J] (B C D E R₁ T : Mat R J)
    (hr : B*R₁ = 1) (ht : (E-D*(R₁*C))*T = 1) :
    fromBlocks B C D E * sol R₁ (R₁*C) (D*R₁) T = 1 := by
  have et : E*T-D*(R₁*C)*T=1 := by rw [← sub_mul,ht]
  have bc : B*(R₁*C)=C := by rw [← mul_assoc,hr,one_mul]
  unfold sol
  rw [fromBlocks_multiply]
  conv => rhs; rw [← fromBlocks_one (l := J) (m := J)]
  apply fromBlocks_inj.mpr
  refine ⟨?_,?_,?_,?_⟩
  · rw [mul_sub,hr,← mul_assoc B,bc,sub_add_cancel]
  · rw [← mul_assoc B,mul_sub,mul_zero,bc,zero_sub,neg_mul,neg_add_cancel]
  · rw [mul_sub,← mul_assoc D (R₁*C),← mul_assoc _ T,← mul_assoc E T]
    rw [sub_add_eq_add_sub,add_sub_assoc,← sub_mul,et,one_mul,zero_sub,add_neg_cancel]
  · rw [← mul_assoc D,mul_sub,mul_zero,zero_sub,neg_mul,add_comm,← sub_eq_add_neg,et]

def Good (ρ : R →+* ℤ) := ∀ x : R, ρ x = 1 → IsUnit x

def InvertibleCost (R : Type) [CommRing R] (ρ : R →+* ℤ) (n : ℕ) (b : ℝ) :=
  ∀ {S : Set R} {A : Mat R (Fin n)}, Consts S → Ready S A → ρ.mapMatrix A = 1 →
    ∃ T B, Cost S b T ∧ Ready T B ∧ A*B = 1

lemma step {ρ : R →+* ℤ} {b : ℝ} (ih : InvertibleCost R ρ n b)
    (fast : Fast C t) (hn : 0 < n) (hs : Consts S)
    {A B D E : Mat R (Fin n)} (ha : Ready S A) (hb : Ready S B) (hd : Ready S D) (he : Ready S E)
    (a : ρ.mapMatrix A = 1) (bc : ρ.mapMatrix B = 0) (ee : ρ.mapMatrix E = 1) :
    ∃ T X, Cost S (2*b+6*(C*(n:ℝ)^t)+4*(n:ℝ)^2) T ∧ Ready T X ∧ fromBlocks A B D E * X = 1 := by
  obtain ⟨_,R₁,p,r,hr⟩ := ih hs ha a
  obtain ⟨_,p₁,u⟩ := mm fast hn (hs.move p) r (hb.move p)
  have q := p.join p₁
  obtain ⟨_,p₂,v⟩ := mm fast hn (hs.move q) (hd.move q) (r.move p₁)
  have q₂ := q.join p₂
  obtain ⟨_,p₃,du⟩ := mm fast hn (hs.move q₂) (hd.move q₂) (u.move p₂)
  have q₃ := q₂.join p₃
  obtain ⟨_,p₄,h⟩ := minus (he.move q₃) du
  have q₄ := q₃.join p₄
  obtain ⟨_,T,p₅,ht,et⟩ := ih (hs.move q₄) h (by rw [map_sub,map_mul,map_mul,bc,mul_zero,mul_zero,ee,sub_zero])
  have q₅ := q₄.join p₅
  have hu := u.move (((p₂.join p₃).join p₄).join p₅)
  have hv := v.move ((p₃.join p₄).join p₅)
  obtain ⟨_,p₆,nu⟩ := minus (A := 0) (fun _ _ => (hs.move q₅).zero) hu
  obtain ⟨_,p₇,nv⟩ := minus (A := 0) (fun _ _ => (hs.move (q₅.join p₆)).zero) (hv.move p₆)
  have q₇ := q₅.join (p₆.join p₇)
  obtain ⟨_,p₈,z⟩ := mm fast hn (hs.move q₇) (nu.move p₇) (ht.move (p₆.join p₇))
  have q₈ := q₇.join p₈
  obtain ⟨_,p₉,w⟩ := mm fast hn (hs.move q₈) (ht.move ((p₆.join p₇).join p₈)) (nv.move p₈)
  have q₉ := q₈.join p₉
  obtain ⟨_,p₁₀,uw⟩ := mm fast hn (hs.move q₉) (hu.move (((p₆.join p₇).join p₈).join p₉)) w
  have tail := (((p₆.join p₇).join p₈).join p₉).join p₁₀
  obtain ⟨_,p₁₁,ans⟩ := minus (r.move (((((p₁.join p₂).join p₃).join p₄).join p₅).join tail)) uw
  refine ⟨_,_,((q₅.join tail).join p₁₁).weaken (by linarith),?_,schur A B D E R₁ T hr et⟩
  rintro (i|i) (j|j)
  · exact ans i j
  · exact (z.move ((p₉.join p₁₀).join p₁₁)) i j
  · exact (w.move (p₁₀.join p₁₁)) i j
  · exact (ht.move (tail.join p₁₁)) i j
end
end SingleSolve
