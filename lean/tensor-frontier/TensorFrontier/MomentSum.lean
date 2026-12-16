import TensorFrontier.Leading

/-! # Sums of products of moments -/
noncomputable section
open Finset Polynomial
open scoped Classical BigOperators
namespace TensorFrontier.Moments

variable {J I L : Type} [Fintype J] [Field L]
    {s : Finset I} {d : I → J → ℕ} {c : I → L} {a : Orders J}

def value (s : Finset I) (d : I → J → ℕ) (c : I → L) (u : J → L) : L :=
  ∑ i ∈ s, c i * term (d i) u

def along (a : Orders J) (s : Finset I) (d : I → J → ℕ) (c : I → L) (u v : J → L) :
    Polynomial L := ∑ i ∈ s, C (c i) * term (d i) (line a u v)

theorem along_eval (u v : J → L) (t : L) :
    (along a s d c u v).eval t = value s d c (u + fun j => v j * t ^ a j) := by
  simp only [along,value,eval_finsetSum,eval_mul,eval_C,line_term]

theorem along_origin (u v : J → L) :
    (along a s d c u v).coeff 0 = value s d c u := by
  simp only [along,value,finsetSum_coeff,coeff_C_mul,term_zero_coeff]

def pos (s : Finset I) (d : I → J → ℕ) (b : J) : Finset I :=
  s.filter (fun i => 0 < d i b)
def absent (s : Finset I) (d : I → J → ℕ) (b : J) : Finset I :=
  s.filter (fun i => ¬ 0 < d i b)
def reduced (d : I → J → ℕ) (b : J) (i : I) := drop b (d i)
def diff (d : I → J → ℕ) (c : I → L) (b : J) (i : I) := c i * (d i b : L)

def Least (a : Orders J) (s : Finset I) (d : I → J → ℕ) (b : J) :=
  ∀ i ∈ s, ∀ j, 0 < d i j → a b ≤ a j

theorem choose_least (a : Orders J) (ex : ∃ i ∈ s, ∃ j, 0 < d i j) :
    ∃ b, Least a s d b ∧ (pos s d b).Nonempty := by
  let z := univ.filter fun j => ∃ i ∈ s, 0 < d i j
  have nz : z.Nonempty := by
    obtain ⟨i,hi,j,hj⟩ := ex
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,i,hi,hj⟩⟩
  obtain ⟨b,hb,le⟩ := exists_min_image z a.val nz
  obtain ⟨i,hi,he⟩ := (mem_filter.mp hb).2
  exact ⟨b,fun k hk j hj => le _ (mem_filter.mpr ⟨mem_univ _,k,hk,hj⟩),
    i,mem_filter.mpr ⟨hi,he⟩⟩

theorem leading {b : J} (h : Least a s d b) (u v : J → L) :
    (along a s d c u v).coeff (a b) =
      v b * value (pos s d b) (reduced d b) (diff d c b) u := by
  rw [along,finsetSum_coeff,value,pos,sum_filter,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [coeff_C_mul,first_coeff a _ _ b _ (h i hi)]
  by_cases e : 0 < d i b
  · rw [ite_eq_left e]
    unfold reduced diff
    ring
  · simp [Nat.eq_zero_of_not_pos e]

theorem delete_variable {b : J} {u : J → L} (hu : u b = 0) :
    value s d c u = value (absent s d b) d c u := by
  unfold value absent
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases h : 0 < d i b
  · rw [remove h,hu,zero_mul,mul_zero,ite_eq_right (not_not.mpr h)]
  · rw [ite_eq_left h]

structure Distinct (s : Finset I) (d : I → J → ℕ) (c : I → L) : Prop where
  ne : s.Nonempty
  nz : ∀ i ∈ s, c i ≠ 0
  inj : Set.InjOn d s

omit [Fintype J] in
theorem Distinct.restrict {r : Finset I} (h : Distinct s d c) (hr : r.Nonempty) (le : r ⊆ s) :
    Distinct r d c :=
  ⟨hr,fun i hi => h.nz i (le hi), h.inj.mono le⟩

omit [Fintype J] in
theorem Distinct.deriv [CharZero L] {b : J} (h : Distinct s d c) (ne : (pos s d b).Nonempty) :
    Distinct (pos s d b) (reduced d b) (diff d c b) := by
  refine ⟨ne,fun i hi => ?_,fun i hi j hj e => ?_⟩
  · obtain ⟨hi,hp⟩ := mem_filter.mp hi
    exact mul_ne_zero (h.nz i hi) (Nat.cast_ne_zero.mpr hp.ne')
  · obtain ⟨hi,hp⟩ := mem_filter.mp hi
    obtain ⟨hj,hq⟩ := mem_filter.mp hj
    exact h.inj hi hj (drop_inj hp hq e)

end TensorFrontier.Moments
