/- Adapted from Wang, Cao, Li and Gao, MechMath/tensor-rank,
revision 021c79dad1d3eed98fb30111c1b64e96103529db,
OddCycleTarget/CliqueCoordinates.lean and CliqueRankBridge.lean. Apache-2.0.
Modified for TensorFrontier and the pinned OpenAI and Lemmata sources.
See THIRD_PARTY.md. -/
import TensorFrontier.RankPrice
import OAI.LinearAlgebra.SpectralBooks.SiteTensor.ExtensionPower
import Lemmata.TensorRank.Main

/-!
# The binary complete-graph bound

The complete-graph theorem of Khoruzhii's Lemmata formalization
is used as a proved lemma, via an exact comparison of the two
rank conventions. Each tensor coordinate retains its original party.
-/
noncomputable section
open Finset OAI.LinearAlgebra.SpectralBooks SiteTensor
open scoped BigOperators NNReal Classical
namespace TensorFrontier.GraphPrice

variable {n d : ℕ} {F : Type*} [Field F]

open Lemmata.TensorRank

theorem same_rank {I : Type} [Fintype I] [Nonempty I] {V : I → Type}
    [∀ i, Fintype (V i)] (T : ArrayTensor F V) :
    rank (ofRaw (body T)) = Tensor.rank T := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have eq (r : ℕ) : T.RankLE r ↔ Tensor.RankLE T r := by
    constructor
    · rintro ⟨v,h⟩
      exact ⟨fun _ => 1,v,funext fun x => by simpa only [one_mul, Tensor.pure_apply] using h x⟩
    · rintro ⟨c,v,h⟩
      refine ⟨fun s i y => (if i = i₀ then c s else 1) * v s i y,?_⟩
      intro x
      simpa only [Tensor.pure_apply,prod_mul_distrib,prod_ite_eq',
        mem_univ,↓reduceIte] using congrFun h x
  exact le_antisymm
    (rank_le_of_le ((cp_iff T _).mp ((eq _).mpr (Tensor.rankLE_rank T))))
    ((Tensor.rank_le_iff _ _).mpr ((eq _).mp ((cp_iff T _).mpr (le_rank _))))

variable [NeZero n] (F)
def clique (n : ℕ) [NeZero n] (d : ℕ) : TensorClass.{0} (Fin n) F :=
  ∏ i : Fin n, ∏ j ∈ Ioi i, wire F d i j

abbrev allPairs (i j : Fin n) := j ≠ i

omit [NeZero n] in
theorem pairSym (i j : Fin n) : allPairs i j → allPairs j i := Ne.symm

theorem clique_class (n : ℕ) [NeZero n] (d : ℕ) :
    ofRaw (body (completeGraph (𝕜 := F) n d)) = clique F n d := by
  have same : completeGraph (𝕜 := F) n d = graphTensor F (@allPairs n) pairSym d := by
    funext x
    unfold completeGraph graphTensor
    split_ifs with h g g
    · rfl
    · exact (g fun i j hij => h i j (Ne.symm hij)).elim
    · exact (h fun i j hij => g i j (Ne.symm hij)).elim
    · rfl
  rw [same]
  refine Eq.trans ?_ ((class_product F (@allPairs n) pairSym (fun _ h => h rfl) d).trans ?_)
  · apply ofRaw_eq_iff.mpr
    exact Raw.reindex_equivalent (fun i => Equiv.refl (GraphCoordinate n d i)) (fun _ => rfl)
  unfold product clique
  apply prod_congr rfl
  intro i _
  refine prod_congr ?_ (fun _ _ => rfl)
  ext j
  simp only [mem_filter,mem_univ,true_and,mem_Ioi,allPairs]
  exact ⟨And.left,fun h => ⟨h,h.ne'⟩⟩

theorem clique_power (n : ℕ) [NeZero n] (d t : ℕ) :
    clique F n (d^t) = clique F n d ^ t := by
  unfold clique wire
  simp_rw [ofRaw_group_diagonal_fin_pow F _ d t]
  simp only [Finset.prod_pow]

theorem clique_bound (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    Real.logb 2 (SiteTensor.asymptoticRank (clique F n 2)) ≤ (n : ℝ)^2 / 4 := by
  have e : SiteTensor.asymptoticRank (clique F n 2) =
      Tensor.asymptoticRank (completeGraph (𝕜 := F) n 2) := by
    unfold SiteTensor.asymptoticRank Tensor.asymptoticRank Tensor.rankRoot
    apply iInf_congr
    intro t
    rw [← clique_power, ← clique_class,same_rank,rank_completeGraph_power]
  rw [e]
  have h := completeGraphBounds (𝕜 := F) n 2 hn (by decide)
  have hp : 0 < Tensor.asymptoticRank (completeGraph (𝕜 := F) n 2) :=
    lt_of_lt_of_le (by positivity) h.1
  exact (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) hp).mpr (by simpa using h.2.1)

end TensorFrontier.GraphPrice
