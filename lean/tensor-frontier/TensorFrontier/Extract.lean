import TensorFrontier.Regroup
import TensorFrontier.Expansion
import TensorFrontier.Quadratic

/-!
# Extracting a full table by polynomially many quadratic substitutions

No step here assumes that taking a coefficient in arbitrarily many
variables is cheap. The cost depends on the input degree, with an
absolute fourth power and a constant depending on the witness.
-/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom

open Net
namespace Kit
variable (D : Kit)
open MvPolynomial
variable {K T : Type} [Field K] [Fintype T] {G : T → Pattern} {k : ℕ}

variable (d : ℕ) (w : D.Hist) (t : D.Tags → K)

theorem restrict_events (P : Pattern) (k : ℕ)
    (f : D.Choice P → MvPolynomial D.Table K) (h : ∀ x, ¬ D.survives P k x → f x = 0) :
    ∑ x, f x = ∑ p : D.Event P k, f p.val := by
  let H := univ.filter (D.survives P k)
  calc
    _ = ∑ x ∈ H, f x :=
      (sum_subset (subset_univ H) (fun x _ hn => h x fun he =>
        hn (mem_filter.mpr ⟨mem_univ _,he⟩))).symm
    _ = _ := sum_subtype H (by simp [H]) f

def filtered (k : ℕ) (c : K) {P : Pattern} (z : D.Choice P) :=
  if D.cost d w z.1 z.2 = D.goal d w k then D.raw w t z.1 z.2 c else 0

theorem by_event (G : T → Pattern) (c : T → K) (hd : ∀ i, (G i).deg ≤ d)
    (hw : ∀ j, w j ≤ d) (hs : score w w ≤ d*d) (hk : k ≤ d) :
    (∑ i, ∑ z : D.Choice (G i), D.filtered d w t k (c i) z) = D.keep G c k t w := by
  rw [keep,Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  have van (z : D.Choice (G i)) (no : ¬ D.survives (G i) k z) :
      D.filtered d w t k (c i) z = 0 := by
    unfold filtered
    split
    · rename_i e
      obtain ⟨_,step,one⟩ := (D.test d w _ _ (hd i) hw hs hk).mp e
      exact ite_eq_right fun h => no ⟨⟨h.1,one,h.2⟩,step⟩
    · rfl
  rw [D.restrict_events _ k _ van]
  apply sum_congr rfl
  intro z _
  have h := z.property.1
  have he : D.cost d w z.val.1 z.val.2 = D.goal d w k ↔
      score w (D.history (G := G) ⟨i,z⟩) = score w w := by
    rw [D.test d w z.val.1 z.val.2 (hd i) hw hs hk]
    exact ⟨fun q => q.1, fun q => ⟨q,z.property.2,h.once⟩⟩
  simp only [filtered,he,raw,
    h.valid,h.balance,contribution,map_mul,eval_C,output,D.emission K _ _ h]
  rfl

theorem sampled {n : ℕ} (f : D.Pos ↪ Fin n) (c : T → K)
    (hd : ∀ i, (G i).deg ≤ d)
    (hw : ∀ j, w j ≤ d) (hs : score w w ≤ d*d) (hk : k ≤ d)
    (S : Finset K) (a : K → K) (ha : ∀ r < limit D.S d,
      ∑ u ∈ S, a u * u^r = if r = D.goal d w k then 1 else 0) :
    D.keep G c k t w = ∑ ξ ∈ S, C (a ξ) *
      aeval (fun j : Fin n × Fin n => D.matrix d w t ξ f j.1 j.2) (source G c n) := by
  simp_rw [D.expand_source d w t _ f G c]
  rw [← D.by_event d w t G c hd hw hs hk]
  simp only [mul_sum]
  rw [sum_comm (s := S)]
  apply sum_congr rfl
  intro i _
  have e := sample_sum S a _ _ ha
    (fun z : D.Choice (G i) => D.raw w t z.1 z.2 (c i))
    (fun z => D.cost d w z.1 z.2) (fun z => D.cost_lt d w z.1 z.2 (hd i) hw)
  simp only [mul_sum] at e
  exact e.symm

theorem interpolate [CharZero K] {n : ℕ} (f : D.Pos ↪ Fin n) (c : T → K)
    (hd : ∀ i, (G i).deg ≤ d)
    (hw : ∀ j, w j ≤ d) (hs : score w w ≤ d*d) (hk : k ≤ d) :
    Quadratic ((2*D.S.target+1)*(d+1)^4) (source G c n) (D.keep G c k t w) := by
  obtain ⟨S,a,hS,ha⟩ := samples (F := K) (limit D.S d) (D.goal d w k)
  refine ⟨S,a,fun ξ j => D.matrix d w t ξ f j.1 j.2,hS.trans_le (limit_le _ _),
    fun ξ j => D.matrix_degree d w t ξ f _ _,?_⟩
  exact D.sampled d w t f c hd hw hs hk S a ha

theorem extraction [CharZero K] {n : ℕ} (hn : D.slotsUsed ≤ n) {c : T → K}
    (hd : ∀ i, (G i).deg ≤ d) (live : ∃ v, D.live G c k v) :
    ∃ W : (D.S.E → Fin D.q) → K, (∀ b, W b ≠ 0) ∧
      Quadratic ((2*D.S.target+1)*(d+1)^4) (source G c n) (State.tableSum D.S.G W) := by
  obtain ⟨w,t,W,hw,hs,hk,hW,eq⟩ := D.selected live hd
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (D.positions_le.trans (hn.trans_eq (Fintype.card_fin n).symm))
  exact ⟨W,hW,eq ▸ D.interpolate d w t f c hd hw hs hk⟩

end Kit
end TensorFrontier.Hom
