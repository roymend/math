import TensorFrontier.FlatInput

/-!
# Coefficients without a positive integral relation

In this case the XOR construction needs only one ordinary color
and one serial value. Evaluating every extra tag at one suffices
to witness noncancellation, even when the pattern is much larger
than the host.
-/
noncomputable section
open Finset OAI OAI.Hierarchy OAI.Computability.VPVNP
open scoped Classical BigOperators
namespace TensorFrontier.Hom
variable {F : Type} [Field F]

open MvPolynomial Net
variable {T : Type} [Fintype T] {G : T → Pattern} {c : T → F} {n d B : ℕ}

def NoCancellation (c : T → F) :=
  ∀ f : T → ℕ, (∃ i, 0 < f i) → (∑ i, c i * (f i : F)) ≠ 0

theorem NoCancellation.degree (h : NoCancellation c) (hn : 0 < n) (i : T) :
    (G i).deg ≤ (source G c n).totalDegree := by
  let z : (G i).Maps n := (fun _ => ⟨0,hn⟩,fun _ => ⟨0,hn⟩)
  let v := (G i).powers z
  have eq : v.degree = (G i).deg := (G i).powers_degree z
  rw [← eq]
  apply MvPolynomial.le_totalDegree
  rw [mem_support_iff,source,coeff_sum]
  simp only [coeff_C_mul,Pattern.coefficient]
  exact h _ ⟨i,(tally_pos _ _).mpr ⟨z,rfl⟩⟩

theorem Kit.positive_live (D : Kit) (h : NoCancellation c) {i : T}
    (he : Eligible D.S (G i) B) (ho : 0 < D.ordinary) (hs : 0 < D.serial)
    (hx : D.extra = 1) :
    ∃ k, ∃ w, D.live G c k w := by
  obtain ⟨a,r,_,flow⟩ := he
  obtain ⟨p⟩ := D.event_of_flow flow ho hs
  let u : D.Pool G (steps a) := ⟨i,p⟩
  let H := D.fiber G (steps a) (D.history u) (D.assignment u)
  have pos : 0 < D.counts H i := by
    have hu : u ∈ H := (D.mem_fiber _ _ _).mpr ⟨rfl,rfl⟩
    exact (D.mult_pos u).trans_le (single_le_sum (f := D.mult)
      (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨hu,rfl⟩))
  refine ⟨steps a,D.history u,D.assignment u,?_⟩
  intro e
  change (∑ p ∈ H, D.contribution c p) = 0 at e
  have eq := (D.by_pattern c H (fun _ _ => (1:F))).symm
  rw [e,map_zero] at eq
  have one (P : Pattern) : P.hom (fun _ _ : Fin D.extra => (1:F)) = 1 := by
    simp [Pattern.hom,hx]
  simp only [combination,one,mul_one] at eq
  exact h (D.counts H) ⟨i,pos⟩ eq

theorem recover_positive [CharZero F] {S : Net} {p : ℕ} {i : T}
    (h : NoCancellation c) (he : Eligible S (G i) B)
    (deg : ∀ j, (G j).deg ≤ d)
    (cost : 1 + overhead S ≤ 2^p) (big : (2^p)^4 ≤ n) :
    Recovers S G c n d (2^p) := by
  let D := palette S p 1 0 1
  obtain ⟨k,live⟩ := D.positive_live h he Nat.one_pos (Nat.succ_pos _) rfl
  apply recover deg _ live
  apply (slots_le ..).trans
  rw [add_zero,mul_one]
  calc
    _ ≤ (1 + overhead S)*(2^p)^3 := by
      rw [add_mul,one_mul]
      exact Nat.add_le_add_right (show 1 ≤ (2^p)^3 from Nat.one_le_pow _ _ (by positivity)) _
    _ ≤ _ := (Nat.mul_le_mul_right _ cost).trans ((pow_succ' (2^p) 3).symm.le.trans big)

end TensorFrontier.Hom
