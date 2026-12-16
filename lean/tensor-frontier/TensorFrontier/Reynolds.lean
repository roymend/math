import TensorFrontier.Expressions

/-!
# Averaging over permutations fixing some names

Only finite averages are used. In characteristic zero their denominators
are nonzero. We separate the averaging identities from the construction
of expressions so there is no assumption about orbit representatives.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Sym

open MvPolynomial
variable {n : ℕ} {F : Type} [Field F] {π ρ : Γ n}
  {S T U : Finset (Name n)} {m : Model} {k b : ℕ}
variable {i j : Name n} {f g : Term F n} {p q : R F n}

namespace Described

theorem sub (u : Described m k S p) (v : Described m k S q) :
    Described m k S (p-q) := by
  simpa [sub_eq_add_neg] using u.add (v.scale (-1))

theorem sum {I : Type} (J : Finset I) (z : I → R F n)
    (h : ∀ i ∈ J, Described m k S (z i)) : Described m k S (∑ i ∈ J, z i) := by
  induction J using Finset.induction_on with
  | empty => rw [sum_empty];exact zero
  | @insert i J no ih =>
    rw [sum_insert no]
    exact (h i (mem_insert_self ..)).add (ih (fun _ e => h _ (mem_insert_of_mem e)))

theorem msum {I : Type} (z : I → R F n) {L : Multiset I}
    (h : ∀ i ∈ L, Described m k S (z i)) : Described m k S (L.map z).sum := by
  induction L using Multiset.induction_on with
  | empty => simpa using (zero : Described m k S (0:R F n))
  | cons i L ih =>
    rw [Multiset.map_cons,Multiset.sum_cons]
    exact (h _ (Multiset.mem_cons_self ..)).add
      (ih (fun _ e => h _ (Multiset.mem_cons_of_mem e)))

end Described

def stabilizer (S : Finset (Name n)) := univ.filter (Fixes S)

theorem stab_mem : π ∈ stabilizer S ↔ Fixes S π := by simp [stabilizer]

def avg (S : Finset (Name n)) (p : R F n) : R F n :=
  C ((stabilizer S).card : F)⁻¹ * ∑ π ∈ stabilizer S, (moves F n).move π p

theorem avg_shift (h : Fixes S π) (p : R F n) :
    avg S ((moves F n).move π p) = avg S p := by
  unfold avg
  apply congrArg (_ * ·)
  apply sum_nbij' (· * π) (· * π⁻¹)
  · exact fun _ hρ => stab_mem.mpr ((stab_mem.mp hρ).mul h)
  · exact fun _ hρ => stab_mem.mpr ((stab_mem.mp hρ).mul h.inv)
  · intro ρ _;simp
  · intro ρ _;simp
  exact fun _ _ => ((moves F n).mul _ _ p).symm

theorem avg_mul (u : (moves F n).Supports S p) (q : R F n) :
    avg S (p*q) = p * avg S q := by
  have z (π : Γ n) (h : π ∈ stabilizer S) :
      (moves F n).move π (p*q) = p * (moves F n).move π q := by
    rw [show (moves F n).move π (p*q) = (moves F n).move π p * (moves F n).move π q
        from map_mul (rename _) p q,u _ (stab_mem.mp h)]
  unfold avg
  rw [sum_congr rfl z,← Finset.mul_sum,mul_left_comm]

theorem avg_C (S : Finset (Name n)) (c : F) (p : R F n) :
    avg S (C c * p) = C c * avg S p :=
  avg_mul (fun _ _ => rename_C ..) p

theorem avg_sum (S : Finset (Name n)) {I : Type} (J : Finset I) (z : I → R F n) :
    avg S (∑ i ∈ J, z i) = ∑ i ∈ J, avg S (z i) := by
  simp only [avg,moves,map_sum]
  rw [sum_comm,Finset.mul_sum]

theorem avg_msum (S : Finset (Name n)) {I : Type} (L : Multiset I) (z : I → R F n) :
    avg S (L.map z).sum = (L.map (fun i => avg S (z i))).sum := by
  induction L using Multiset.induction_on with
  | empty => simp [avg,moves]
  | cons i L ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,Multiset.map_cons,Multiset.sum_cons,← ih]
    simp [avg,moves,sum_add_distrib,mul_add]

variable [CharZero F]

theorem average_same {I : Type} (J : Finset I) (z : I → R F n) (ne : J.Nonempty)
    (eq : ∀ i ∈ J, z i = p) :
    C (J.card : F)⁻¹ * (∑ i ∈ J, z i) = p := by
  have ht : (J.card : F) ≠ 0 := (Nat.cast_ne_zero.mpr (card_pos.mpr ne).ne')
  rw [sum_congr rfl eq,sum_const,nsmul_eq_mul,
    ← map_natCast (C : F →+* R F n),← mul_assoc,← map_mul,inv_mul_cancel₀ ht,map_one,one_mul]

theorem avg_fixed (h : (moves F n).Supports S p) : avg S p = p :=
  average_same _ _ ⟨1,stab_mem.mpr (.one _)⟩ (fun _ he => h _ (stab_mem.mp he))


end TensorFrontier.Hom.Sym
