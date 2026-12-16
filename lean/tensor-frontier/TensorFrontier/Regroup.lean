import TensorFrontier.TagPolynomial
import TensorFrontier.Isolation
import TensorFrontier.Tables

/-!
# One score, one full weighted table

Group by history and assignment before isolating. A history absent from
the support may have many representatives, even at the selected score.
Its entire contribution vanishes after regrouping.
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

def keep (G : T → Pattern) (c : T → K) (k : ℕ) (t : D.Tags → K) (w : D.Hist) :=
  ∑ p : D.Pool G k, if score w (D.history p) = score w w then
    C (eval t (D.contribution c p)) * D.word K w (D.history p) (D.assignment p)
    else 0

def block (G : T → Pattern) (c : T → K) (k : ℕ) (t : D.Tags → K) (w v : D.Hist) :=
  ∑ b, C (eval t (D.coefficient G c k v b)) * D.word K w v b

theorem regroup (G : T → Pattern) (c : T → K) (k : ℕ) (t : D.Tags → K) (w : D.Hist) :
    D.keep G c k t w = ∑ v ∈ (univ : Finset (D.Pool G k)).image D.history,
      if score w v = score w w then D.block G c k t w v else 0 := by
  unfold keep
  have h (p : D.Pool G k) (hp : p ∈ univ) : D.history p ∈ univ.image D.history :=
    mem_image_of_mem D.history hp
  rw [← sum_fiberwise_of_maps_to h]
  apply sum_congr rfl
  intro v _
  by_cases he : score w v = score w w
  · rw [ite_eq_left he,block,← sum_fiberwise _ D.assignment]
    apply sum_congr rfl
    intro b _
    rw [coefficient,fiber,filter_filter,map_sum,map_sum,sum_mul]
    apply sum_congr rfl
    intro p hp
    obtain ⟨hv,hb⟩ := (mem_filter.mp hp).2
    rw [hv,hb,ite_eq_left he]
  · rw [ite_eq_right he]
    apply sum_eq_zero
    intro p hp
    rw [(mem_filter.mp hp).2,ite_eq_right he]

theorem live_event {c : T → K} {w : D.Hist} (h : D.live G c k w) :
    ∃ p : D.Pool G k, D.history p = w := by
  obtain ⟨b,hb⟩ := h
  have ne : (D.fiber G k w b).Nonempty := by
    by_contra no
    exact hb (by simp only [coefficient,not_nonempty_iff_eq_empty.mp no,sum_empty])
  obtain ⟨p,hp⟩ := ne
  exact ⟨p,((D.mem_fiber p w b).mp hp).1⟩

theorem selected [CharZero K] {c : T → K} (h : ∃ v, D.live G c k v) {d : ℕ}
    (hd : ∀ i, (G i).deg ≤ d) :
    ∃ (w : D.Hist) (t : D.Tags → K) (W : (D.S.E → Fin D.q) → K),
      (∀ j, w j ≤ d) ∧ score w w ≤ d*d ∧ k ≤ d ∧ (∀ b, W b ≠ 0) ∧
      D.keep G c k t w = State.tableSum D.S.G W := by
  let H := (univ : Finset (D.Pool G k)).image D.history
  let L := H.filter (D.live G c k)
  have ne : L.Nonempty := by
    obtain ⟨v,hv⟩ := h
    obtain ⟨p,hp⟩ := D.live_event hv
    exact ⟨v,mem_filter.mpr ⟨mem_image.mpr ⟨p,mem_univ _,hp⟩,hv⟩⟩
  obtain ⟨w,hw,uniq⟩ := isolate L ne
  obtain ⟨hin,hl⟩ := mem_filter.mp hw
  obtain ⟨t,ht⟩ := D.simultaneous hl
  obtain ⟨p,hp⟩ := D.live_event hl
  have bound (j) : w j ≤ d := hp ▸ (tally_le (D.ink p.2.val.1 p.2.val.2) j).trans (hd p.1)
  have tot : ∑ j, w j ≤ d := by
    rw [← hp,history,hist,tally_total]
    exact hd p.1
  have ks : k ≤ d := by
    rw [← p.2.property.2,steps]
    exact card_filter_le _ _ |>.trans (card_univ.trans_le (hd p.1))
  refine ⟨w,t,fun b => eval t (D.coefficient G c k w (D.number.symm b)),bound,
    score_bound bound tot,ks,fun _ => ht _,?_⟩
  rw [D.regroup,sum_eq_single_of_mem w hin]
  · rw [ite_eq_left rfl,block,State.tableSum,← D.number.sum_comp]
    simp only [Equiv.symm_apply_apply,D.word_same]
  · intro v hv hvw
    split
    · rename_i eq
      have no : ¬ D.live G c k v := fun hl' =>
        (uniq v (mem_filter.mpr ⟨hv,hl'⟩) hvw).ne eq
      unfold live at no
      push Not at no
      simp [block,no]
    · rfl

end Kit
end TensorFrontier.Hom
