import TensorFrontier.Relabel

/-!
# Independent sign choices at the pattern vertices

Every active position has one sign bit per test. Ordinary positions
have no bits. Summation over these choices retains precisely the
balanced terms, each with a positive integral multiplicity.
-/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom

namespace Net
variable {S : Net} {P : Pattern} {r : P.V → S.Role} {a : S.Act P}


abbrev Tests (r : S.Role) := { _k : S.Key // r ≠ .plain }
abbrev Aux (r : S.Role) := Tests r → Bool

theorem aux_plain (S : Net) : Fintype.card (Aux (S := S) .plain) = 1 := by
  have : IsEmpty (Tests (S := S) .plain) := ⟨fun k => k.property rfl⟩
  simp [Aux]

theorem aux_le (r : S.Role) : Fintype.card (Aux r) ≤ 2 ^ Fintype.card S.Key := by
  rw [Fintype.card_fun,Fintype.card_bool]
  exact Nat.pow_le_pow_right (by decide) (Fintype.card_le_of_injective
    (fun k : Tests r => k.val) Subtype.val_injective)

variable (K : Type) [CommRing K]

def sign (r : S.Role) (o : Option S.E) (z : Aux r) : K :=
  ∏ k, if z k then (-1:K) ^ S.charge r o k.val else 1

theorem sign_off (r : S.Role) (z : Aux r) : sign K r none z = 1 := by
  apply prod_eq_one
  intro k _
  have e : S.charge r none k.val = 0 := by
    cases r <;> cases h : k.val <;> simp [charge,mark]
  simp [e]

private theorem bit_sum (m : ℕ) :
    (∑ b : Bool, if b then (-1:K)^m else 1) = if Even m then 2 else 0 := by
  rw [Fintype.sum_bool]
  by_cases h : Even m
  · simp [h,h.neg_one_pow,one_add_one_eq_two]
  · simp [h,(Nat.not_even_iff_odd.mp h).neg_one_pow]

def mass (r : P.V → S.Role) := ∏ v, Fintype.card (Aux (r v))

omit [CommRing K] in
theorem mass_pos (r : P.V → S.Role) : 0 < mass r :=
  prod_pos fun _ _ => Fintype.card_pos

theorem sum_at (r : S.Role) (a : S.Act P) (v : P.V) :
    (∑ z : Aux r, ∏ i ∈ active a v, sign K r (a i.1) z) =
      if ∀ k, Even (∑ i ∈ active a v, S.charge r (a i.1) k)
        then (Fintype.card (Aux r) : K) else 0 := by
  let d (k : S.Key) := ∑ i ∈ active a v, S.charge r (a i.1) k
  let f (k : Tests r) (b : Bool) : K := if b then (-1:K)^(d k.val) else 1
  have prod (z : Aux r) : (∏ i ∈ active a v, sign K r (a i.1) z) =
      ∏ k, f k (z k) := by
    simp only [sign]
    rw [prod_comm]
    apply prod_congr rfl
    intro k _
    cases z k <;> simp [f, d, prod_pow_eq_pow_sum]
  simp_rw [prod]
  rw [← Fintype.prod_sum]
  simp only [f,bit_sum]
  by_cases he : ∀ k, Even (d k)
  · rw [ite_eq_left he]
    simp only [he, ↓reduceIte,prod_const,card_univ,Fintype.card_fun,Fintype.card_bool,
      Nat.cast_pow,Nat.cast_ofNat]
  · rw [ite_eq_right he]
    obtain ⟨k,hk⟩ := not_forall.mp he
    have hr : r ≠ .plain := by
      rintro rfl
      simp [d,charge] at hk
    exact prod_eq_zero (mem_univ (⟨k,hr⟩ : Tests r)) (ite_eq_right hk)

def phase (r : P.V → S.Role) (a : S.Act P) (z : ∀ v, Aux (r v)) : K :=
  ∏ i : P.Flag, sign K (r (P.endpoint i)) (a i.1) (z (P.endpoint i))

theorem phase_sum (r : P.V → S.Role) (a : S.Act P) :
    ∑ z, phase K r a z = if Balanced r a then (mass r : K) else 0 := by
  let f (v : P.V) (b : Aux (r v)) := ∏ i ∈ active a v, sign K (r v) (a i.1) b
  have eq (z : ∀ v, Aux (r v)) : phase K r a z = ∏ v, f v (z v) := by
    unfold phase
    rw [active_prod a _ (fun i h => by rw [h,sign_off])]
    apply prod_congr rfl
    intro v _
    apply prod_congr rfl
    intro i hi
    exact congrArg (fun x => sign K (r x) (a i.1) (z x)) (active_iff.mp hi).1
  simp_rw [eq]
  rw [← Fintype.prod_sum]
  simp only [f,sum_at]
  by_cases hb : Balanced r a
  · rw [ite_eq_left hb,mass,Nat.cast_prod]
    exact prod_congr rfl fun v _ => ite_eq_left (hb v)
  · rw [ite_eq_right hb]
    obtain ⟨v,hv⟩ := not_forall.mp hb
    exact prod_eq_zero (mem_univ v) (ite_eq_right hv)

end Net
end TensorFrontier.Hom
