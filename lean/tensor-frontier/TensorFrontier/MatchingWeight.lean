import TensorFrontier.MatchingLabels

/-!
# No cancellation after the two selections

For a surviving term each side contributes the same sign. The
coefficient is the number of colorful subsets times a product of
ordinary factorials. It is convenient to record it as a natural number.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj

open MvPolynomial
variable {F σ : Type} [Field F] {k q : ℕ}
  (G : Pattern) (x : Left G k q) (y : Right G k q)

def admissible :=
  (active x = Sq k ∧ (used x).card = k) ∧ (active y = Sq k ∧ (used y).card = k)

def good := univ.filter (colorful (marks G x y))

def weight : ℕ :=
  if admissible G x y then (good G x y).card * (ways x * ways y) else 0

theorem weight_pos (h : admissible G x y)
    (e : ∃ S, colorful (marks G x y) S) : 0 < weight G x y := by
  have d : 0 < (good G x y).card := by
    obtain ⟨S,a⟩ := e
    exact card_pos.mpr ⟨S,mem_filter.mpr ⟨mem_univ _,a⟩⟩
  simp only [weight,h,↓reduceIte]
  exact Nat.mul_pos d (Nat.mul_pos (ways_pos _) (ways_pos _))

private theorem signed (F : Type) [Field F] {S : Finset G.E}
    (h : colorful (marks G x y) S) :
    factor F k (Sq k) x * factor F k (Sq k) y =
      if admissible G x y then ((ways x * ways y : ℕ) : F) else 0 := by
  obtain ⟨f,g⟩ := rich_both h.2
  rw [factor_exact F x f.size,factor_exact F y g.size,admissible,Nat.cast_mul]
  split_ifs with a b c <;> try simp_all only [and_true,not_true_eq_false,
    and_false,zero_mul,mul_zero]
  rw [mul_mul_mul_comm,← mul_pow,neg_one_mul,neg_neg,one_pow,one_mul]

variable [NeZero q]

theorem positive_entry (T : Table k q σ F) :
    C (factor F k (Sq k) x * factor F k (Sq k) y) *
      (∑ S : Finset G.E, if colorful (marks G x y) S then ∏ e ∈ S, entries G T x y e else 0) =
      C (weight G x y : F) * target T (read x) (read y) := by
  rw [← sum_filter]
  change C _ * (∑ S ∈ good G x y, ∏ e ∈ S, entries G T x y e) = _
  rcases (good G x y).eq_empty_or_nonempty with e|⟨S,hS⟩
  · simp [e,weight]
  have h := (mem_filter.mp hS).2
  rw [signed G x y F h,weight]
  split
  next p =>
    have a : (∑ S ∈ good G x y, ∏ e ∈ S, entries G T x y e) =
        ∑ _ ∈ good G x y, target T (read x) (read y) :=
      sum_congr rfl fun _ u => entry_product T (mem_filter.mp u).2 p.1.2 p.2.2
    simp only [a,sum_const,nsmul_eq_mul,Nat.cast_mul,map_mul,map_natCast]
    ring
  · simp

abbrev Alloc (k q : ℕ) := Left G k q × Right G k q

def words (z : Alloc G k q) := (read z.1,read z.2)

def mass (a b : Fin k → Fin q) : ℕ :=
  ∑ z : {z : Alloc G k q // words G z = (a,b)}, weight G z.val.1 z.val.2

theorem positive_sum (T : Table k q σ F) :
    filtered G T = ∑ a : Fin k → Fin q, ∑ b : Fin k → Fin q,
      C (mass G a b : F) * target T a b := by
  unfold filtered
  simp_rw [positive_entry]
  let f (z : Alloc G k q) :=
    C (weight G z.1 z.2 : F) * target T (words G z).1 (words G z).2
  calc
    _ = ∑ z, f z := (Fintype.sum_prod_type f).symm
    _ = _ := by
      rw [← Fintype.sum_fiberwise (words G) f,Fintype.sum_prod_type]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      rw [mass,Nat.cast_sum,map_sum,sum_mul]
      refine sum_congr rfl fun z _ => ?_
      simp only [f,z.property]

end TensorFrontier.Hom.Inj
