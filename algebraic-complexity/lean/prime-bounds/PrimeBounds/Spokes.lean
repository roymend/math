import PrimeBounds.Spine
/-! # Orthogonal radial coordinates for old and new tips -/
noncomputable section
open OAI.MatrixMultiplication OAI.LinearAlgebra.SpectralBooks
open OAI.HyperbolicObstruction Filter Set
open scoped Classical Topology RealInnerProductSpace
namespace PrimeBounds
open SiteTensor SiteTensor.BookFactors PermutationStretch
variable {K X Y : Type} [Field K] [MetricSpace X] [MetricSpace Y]

variable {E : Type} [NormedAddCommGroup E]
open OAI.LinearAlgebra.SpectralBooks.Book


/-- Discharged by the prime flats theorem in the public-facing statements. -/
def Flats (K : Type) [Field K] : Prop :=
  ∀ n : ℕ, Nonempty (SpectralPlacementPrices K (EuclideanSpace ℝ (Fin n)))

theorem Flats.space (h : Flats K) (V : Type) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    Nonempty (SpectralPlacementPrices K V) := by
  obtain ⟨P⟩ := h (Module.finrank ℝ V)
  exact ⟨P.pullback _ (stdOrthonormalBasis ℝ V).repr.isometry⟩

abbrev Eu (I : Type) := EuclideanSpace ℝ I

variable {I J : Type} [Fintype I] [Fintype J]
def left (J : Type) (x : Eu I) : Eu (I ⊕ J) := WithLp.toLp 2 (Sum.elim x (fun _ => 0))

@[simp] theorem left_zero (I J : Type) : left J (0 : Eu I) = 0 := by
  ext i
  cases i <;> rfl

omit [Fintype I] in
@[simp] theorem left_off (J : Type) (x : Eu I) (i : J) : left J x (.inr i) = 0 := rfl

theorem left_iso : Isometry (left J (I:=I)) := by
  apply Isometry.of_dist_eq
  intro u v
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  simp [dist_eq_norm,EuclideanSpace.norm_sq_eq,Fintype.sum_sum_type,left]

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def radial (s : E → V) (v : V) (x : Lift E) : V := s x.fst + x.snd • v

theorem radial_iso {s : E → V} {v : V} (hs : Isometry s) (hv : ‖v‖ = 1)
    (ho : ∀ x, inner ℝ (s x) v = 0) : Isometry (radial s v) := by
  apply Isometry.of_dist_eq
  intro u w
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [dist_eq_norm,radial,radial,add_sub_add_comm,← sub_smul,norm_add_sq_real,
    real_inner_smul_right,inner_sub_left,ho,ho,sub_self,mul_zero,mul_zero,add_zero,
    ← dist_eq_norm,hs.dist_eq,dist_eq_norm,dist_eq_norm,WithLp.prod_norm_sq_eq_of_L2,
    norm_smul,hv,mul_one]
  rfl

theorem radial_tip {s : E → V} {v : V} {a : ℝ} (hs : Isometry s) (h0 : s 0 = 0)
    (hv : ‖v‖ = 1) (ho : ∀ x, inner ℝ (s x) v = 0) (ha : a ∈ Icc (0:ℝ) 1) :
    Tip s (a • v) a := by
  refine ⟨ha,radial s v,fun u _ w _ => (radial_iso hs hv ho).dist_eq u w,?_,?_⟩
  · intro u _
    simp [radial,horizontal]
  · simp [radial,vertical,h0]

theorem unit_tip {s : E → V} {v : V} (hs : Isometry s) (h0 : s 0 = 0)
    (hv : ‖v‖ = 1) (ho : ∀ x, inner ℝ (s x) v = 0) : Tip s v 1 := by
  simpa using radial_tip hs h0 hv ho (a:=1) ⟨zero_le_one,le_rfl⟩

variable [DecidableEq I] {P : SpectralPlacementPrices K X} {Q : SpectralPlacementPrices K Y}
    {f : Eu I → X} {i : I}

theorem Opened.tip (d : Opened P Q (shift f i)) {s : E → Eu I} {v : Eu I} {a : ℝ}
    (hs : Isometry s) (h0 : s 0 = 0) (hsp : ∀ x, s x i = 0) (hv : ‖v‖ = 1)
    (ho : ∀ x, inner ℝ (s x) v = 0) (hi : 0 ≤ v i) (ha : a ∈ Icc (0:ℝ) 1) :
    Tip (d.old.map ∘ f ∘ s) (d.unitPage (a • v)) a := by
  have he := radial_iso hs hv ho
  have hz : radial s v 0 = 0 := by simp [radial,h0]
  have hp (u : Lift E) (hu : u ∈ upper E) : 0 ≤ radial s v u i := by
    simp only [radial,PiLp.add_apply,hsp,zero_add,PiLp.smul_apply,smul_eq_mul]
    exact mul_nonneg hu.1 hi
  refine ⟨ha,d.unitPage ∘ radial s v,?_,?_,?_⟩
  · intro u hu w hw
    exact (d.unitPage_dist (hp u hu) (hp w hw)
      ((he.norm_map_of_map_zero hz _).trans_le hu.2)
      ((he.norm_map_of_map_zero hz _).trans_le hw.2)).trans (he.dist_eq u w)
  · intro u hu
    simpa [radial,horizontal] using
      d.unitPage_agree (hsp u) ((hs.norm_map_of_map_zero h0 _).trans_le hu)
  · simp [radial,vertical,h0]

end PrimeBounds
