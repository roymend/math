import TensorFrontier.TagCount
import TensorFrontier.InjectColors

/-! # Noncancellation by the injective coloring -/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom

open Net
namespace Kit
variable (D : Kit)
open MvPolynomial
variable {K T : Type} [Field K] [Fintype T] {G : T → Pattern} {k : ℕ}


theorem distinct_live [CharZero K] (c : T → K) (hc : ∀ j, c j ≠ 0)
    {i : T} {B : ℕ} (hG : Reduced G) (hm : Maximal D.S G B i)
    (he : Eligible D.S (G i) B) (hl : (G i).l ≤ D.ordinary) (hr : (G i).r ≤ D.ordinary)
    (room : 2*B ≤ D.q*D.serial) (ho : 0 < D.extra) :
    ∃ k ≤ B, ∃ w, D.live G c k w := by
  obtain ⟨a,r,hk,flow⟩ := he
  obtain ⟨p,left,right⟩ := D.inject_event flow hl hr ((Nat.mul_le_mul_left 2 hk).trans room)
  let k := steps a
  let u : D.Pool G k := ⟨i,p⟩
  let z : (G i).V → Fin D.extra := fun _ => ⟨0,ho⟩
  let t := D.signature p.val.1 z
  let W := D.history u
  let b := D.assignment u
  let H := D.fiber G k W b
  let n (x : D.Pool G k) := D.mult x * (D.witnesses x.2.val.1 t).card
  have key (x : D.Pool G k) :
      (D.contribution c x).coeff t = c i * (n x : K) := by
    rw [D.contribution_coeff]
    change c x.1 * (n x : K) = _
    by_cases hn : (D.witnesses x.2.val.1 t).Nonempty
    · exact congrArg (fun j => c j * (n x : K))
        (D.identify hG hm p.val.1 z left right hk x hn).symm
    · simp [n,not_nonempty_iff_eq_empty.mp hn]
  have pos : 0 < ∑ x ∈ H, n x := by
    have hu : u ∈ H := (D.mem_fiber _ _ _).mpr ⟨rfl,rfl⟩
    have hp : 0 < n u := Nat.mul_pos (D.mult_pos _) (card_pos.mpr
      ⟨z,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)
    exact hp.trans_le (single_le_sum (f := n) (fun _ _ => Nat.zero_le _) hu)
  refine ⟨k,hk,W,b,fun hzero => ?_⟩
  have h : (D.coefficient G c k W b).coeff t = c i * ((∑ x ∈ H, n x : ℕ) : K) := by
    rw [coefficient,coeff_sum,Nat.cast_sum,mul_sum]
    exact sum_congr rfl fun x _ => key x
  exact mul_ne_zero (hc i) (Nat.cast_ne_zero.mpr pos.ne') (h.symm.trans (by rw [hzero]; rfl))

/-- Extend any eligible pattern to one maximal under simultaneous
increase of the two sides. -/
theorem maximal_exists (S : Net) {i : T} {B : ℕ} (he : Eligible S (G i) B) :
    ∃ j, Eligible S (G j) B ∧ (G i).l ≤ (G j).l ∧ (G i).r ≤ (G j).r ∧ Maximal S G B j := by
  let H := univ.filter fun j => Eligible S (G j) B ∧ (G i).l ≤ (G j).l ∧ (G i).r ≤ (G j).r
  have ne : H.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,he,le_rfl,le_rfl⟩⟩
  obtain ⟨j,hj,hm⟩ := H.exists_max_image (fun j => (G j).l + (G j).r) ne
  obtain ⟨e,l,r⟩ := (mem_filter.mp hj).2
  refine ⟨j,e,l,r,fun x hx lx rx => ?_⟩
  have := hm x (mem_filter.mpr ⟨mem_univ _,hx,l.trans lx,r.trans rx⟩)
  omega

end Kit
end TensorFrontier.Hom
