import TensorFrontier.HighPart

/-! # Combining equal formal monomials before the sparse test -/
noncomputable section
open Finset Polynomial
open scoped Classical BigOperators
namespace TensorFrontier.Moments

variable {J I L : Type} [Fintype J] [Field L]
    {s : Finset I} {d : I → J → ℕ} {c : I → L} {a : Orders J}

def combined (s : Finset I) (d : I → J → ℕ) (c : I → L) (e : J → ℕ) : L :=
  ∑ i ∈ s with d i = e, c i

def support (s : Finset I) (d : I → J → ℕ) (c : I → L) :=
  (s.image d).filter (fun e => combined s d c e ≠ 0)

theorem single_source [CharZero L] {e : J → ℕ} {z : L} (hn : z ≠ 0)
    (ex : ∃ i ∈ s, d i = e) (same : ∀ i ∈ s, d i = e → c i = z) :
    combined s d c e ≠ 0 := by
  let B := s.filter (fun i => d i = e)
  have hb : B.Nonempty := filter_nonempty_iff.mpr ex
  change ∑ i ∈ B, c i ≠ 0
  rw [sum_congr (s₂ := B) (g := fun _ => z) rfl
    (fun i hi => same i (mem_filter.mp hi).1 (mem_filter.mp hi).2),sum_const,nsmul_eq_mul]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (card_pos.mpr hb).ne') hn

theorem collect (s : Finset I) (d : I → J → ℕ) (c : I → L) (u : J → L) :
    value (support s d c) id (combined s d c) u = value s d c u := by
  unfold value support
  rw [sum_filter]
  have part := sum_fiberwise_of_maps_to (s := s) (t := s.image d) (g := d)
    (fun i hi => mem_image_of_mem d hi) (fun i => c i * term (d i) u)
  refine Eq.trans ?_ part
  apply sum_congr rfl
  intro e _
  rw [id_eq, show (if combined s d c e ≠ 0 then combined s d c e * term e u else 0) =
    combined s d c e * term e u by split <;> simp_all]
  rw [combined,sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

theorem collected_nonzero {K : Type} [Field K] [CharZero K] [Algebra K L] [CharZero L]
    [IsAlgClosed L] (rich : Rich K L) (a : Orders J) {k t m : ℕ}
    (hc : s.card ≤ 2^t) (high : ∀ i ∈ s, k ≤ length (d i))
    (ne : ∃ i ∈ s, combined s d c (d i) ≠ 0)
    (w : Finset I) (low : ∀ i ∈ w, length (d i) < k) (room : cost t 0 + k ≤ m) :
    ∃ x : Fin m → L, value s d c (fun j => moment x (a j)) +
      value w d c (fun j => moment x (a j)) ≠ 0 := by
  obtain ⟨i,hi,hn⟩ := ne
  have hs : Distinct (support s d c) id (combined s d c) :=
    ⟨⟨d i,mem_filter.mpr ⟨mem_image_of_mem d hi,hn⟩⟩,fun _ h => (mem_filter.mp h).2,
      Function.injective_id.injOn⟩
  have hc' : (support s d c).card ≤ 2^t :=
    (card_filter_le _ _).trans (card_image_le.trans hc)
  have high' (e) (he : e ∈ support s d c) : k ≤ length (id e) := by
    obtain ⟨l,hl,rfl⟩ := mem_image.mp (mem_filter.mp he).1
    exact high l hl
  simpa only [collect] using high_nonzero rich a hs hc' high' w d c low room

end TensorFrontier.Moments
