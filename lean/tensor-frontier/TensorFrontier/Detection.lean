import TensorFrontier.Extract

/-!
# A witness that survives every alternative representation

The other expression for the polynomial may use arbitrarily many
patterns of arbitrary degree. For equality testing the interpolation
range can be chosen *after* seeing both expressions. The host matrix,
event condition and nonvanishing tag test stay fixed.
-/
noncomputable section
open Finset OAI OAI.Hierarchy MvPolynomial
open scoped Classical BigOperators
namespace TensorFrontier.Hom
open Net

variable {K T : Type} [Field K] [Fintype T] {G : T → Pattern}
    {c : T → K} {k n : ℕ}

/-- At least one term of every alternative expression contains the
prescribed wire pattern. Zero coefficient terms cannot serve. -/
def Detects (S : Net) (p : MvPolynomial (Fin n × Fin n) K) :=
  ∀ (J : Type) [Fintype J] (H : J → Pattern) (z : J → K), p = source H z n →
    ∃ j B, z j ≠ 0 ∧ Eligible S (H j) B

namespace Kit
variable (D : Kit)

theorem keep_witness {t : D.Tags → K} {w : D.Hist}
    (h : D.keep G c k t w ≠ 0) :
    ∃ j B, c j ≠ 0 ∧ Eligible D.S (G j) B := by
  by_contra no
  apply h
  apply sum_eq_zero
  intro p _
  have e : c p.1 = 0 := by
    by_contra ne
    exact no ⟨p.1,k,ne,p.2.val.2,D.roles p.2.val.1,p.2.property.2.le,p.2.property.1⟩
  simp [contribution,e]

theorem detects [CharZero K] (hn : D.slotsUsed ≤ n) (live : ∃ v, D.live G c k v) :
    Detects D.S (source G c n) := by
  intro J _ H z eq
  let d := univ.sup (fun i => (G i).deg) + univ.sup (fun j => (H j).deg)
  have dg (i) : (G i).deg ≤ d := (le_sup (f := fun i => (G i).deg)
    (mem_univ i)).trans (Nat.le_add_right ..)
  have dh (j) : (H j).deg ≤ d := (le_sup (f := fun j => (H j).deg)
    (mem_univ j)).trans (Nat.le_add_left ..)
  obtain ⟨w,t,W,hw,hs,hk,hW,good⟩ := D.selected live dg
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (D.positions_le.trans (hn.trans_eq (Fintype.card_fin n).symm))
  obtain ⟨U,a,_,ha⟩ := samples (F := K) (limit D.S d) (D.goal d w k)
  apply D.keep_witness (k := k) (t := t) (w := w)
  rw [D.sampled d w t f z dh hw hs hk U a ha, ← eq,
    ← D.sampled d w t f c dg hw hs hk U a ha,good]
  intro h0
  let b := D.number 0
  have h := State.weighted_coeff D.S.G W b
  rw [h0] at h
  exact hW b (by simpa using h.symm)

end Kit
end TensorFrontier.Hom
