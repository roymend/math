import PrimeBounds.SwitchTerms
/-! # The ordered exterior switch and its diagonal consequence -/
noncomputable section
open OAI.MatrixMultiplication OAI.LinearAlgebra.SpectralBooks
open SiteTensor Filter
open scoped Classical BigOperators
namespace PrimeBounds
variable {K X A B I : Type} [Field K] [MetricSpace X]
variable {P : SpectralPlacementPrices K X}

namespace Twist

variable {R : Type} [Fintype R] [Nonempty R] [Fintype A]


variable (P : SpectralPlacementPrices K X) {U : Four A → K}

theorem switch [CharP K 2] (H : Lists R U) (p q y z : X)
    (hp : dist p q ≤ 1) (hy : dist y q = 1) (hz : dist z q = 1) (he : dist y z = 2) :
    h₄ P U p q y z ≤ max (P.diagonal {p,y,z} * fee R) (h₄ P (polar U) p q y z) + 10 := by
  by_cases hU : U = 0
  · subst U
    have h0 : h₄ P (0 : Four A → K) p q y z = 0 := P.zero_tensor _ rfl _
    rw [h0]
    exact add_nonneg (le_max_of_le_left (mul_nonneg (P.diagonal_nonneg _) (fee_nonneg _)))
      (by norm_num)
  have : Nonempty X := ⟨p⟩
  have hc : h₆ P (first U + second U + repair (polar U)) p q y z =
      h₄ P U p q y z + pathCost A y q z := by
    rw [← switch_id,show pathCost A y q z = dist y z * fee (Finset A) by
      rw [pathCost,dist_comm q z,he,hy,hz]; ring]
    exact (table₆ P _ p q y z).unique
      ((table₄ P U p q y z).pair (wireTable P y z _) hU wire_ne)
  have h1 := first_bound P H p q y z
  have h2 := second_bound P H p q y z
  have h3 := repair_bound P (polar U) p q y z
  have h4 := h₆_add P (first U) (second U) p q y z q
  have h5 := h₆_add P (first U + second U) (repair (polar U)) p q y z q
  rw [hc] at h5
  rw [hy,hz,dist_self] at h4 h5
  have u := le_max_left (P.diagonal {p,y,z} * fee R) (h₄ P (polar U) p q y z)
  have v := le_max_right (P.diagonal {p,y,z} * fee R) (h₄ P (polar U) p q y z)
  have hw := max_le h1 h2
  rcases max_choice (h₆ P (first U + second U) p q y z)
    (h₆ P (repair (polar U)) p q y z) with h|h <;> rw [h] at h5 <;> linarith

theorem switch_pair [CharP K 2] (H : Lists R U) (p q y z : X)
    (hp : dist p q ≤ 1) (hy : dist y q = 1) (hz : dist z q = 1) (he : dist y z = 2) :
    max (h₄ P U p q y z) (h₄ P U q p y z) ≤
      max (P.diagonal {p,y,z} * fee R) (h₄ P (polar U) p q y z) + 10 := by
  have h := switch P H.rev p q z y hp hz hy ((dist_comm z y).trans he)
  rw [hrev,polar_rev,hrev,← hflip P (polar U),polar_flip,
    show ({p,z,y} : Finset X) = {p,y,z} by rw [Finset.pair_comm z y]] at h
  exact max_le (switch P H p q y z hp hy hz he) h

def diag (U : Four A → K) (x : Three A) := U (x.1,x.1,x.2)

theorem diagonal_price (U : Four A → K) (p y z : X) :
    h₃ P (diag U) p y z ≤ h₄ P U p p y z := by
  have : Nonempty X := ⟨p⟩
  apply (table₃ P (diag U) p y z).bound (table₄ P U p p y z).supply
    (k:=fun x i => (ind x.1 i.1 * ind x.1 i.2.1) * ind x.2.1 i.2.2.1 * ind x.2.2 i.2.2.2)
  · refine Factors.mul (Factors.mul (site p ?_) (site y ?_)) (site z ?_)
    · intro a b i j h e
      dsimp only
      rw [h.1 rfl,e.1 rfl,e.2.1 rfl]
    · intro a b i j h e
      dsimp only
      rw [h.2.1 rfl,e.2.2.1 rfl]
    · intro a b i j h e
      dsimp only
      rw [h.2.2 rfl,e.2.2.2 rfl]
  · rintro ⟨x,y,z⟩
    simp [diag,Fintype.sum_prod_type,ind,mul_ite]

/-- The coefficient array of tr(XYZ). -/
def cycle (x : Three (A × A)) : K :=
  ind x.1.2 x.2.1.1 * ind x.1.1 x.2.2.2 * ind x.2.1.2 x.2.2.1

theorem cycle_price (A : Type) [Fintype A] [Nonempty A] (p y z : X) :
    h₃ P (cycle : Three (A × A) → K) p y z = (dist p y + dist p z + dist y z) * fee A := by
  have : Nonempty X := ⟨p⟩
  let e : Three (A × A) ≃ ((A × A) × (A × A)) × (A × A) :=
    ⟨fun x => (((x.1.2,x.2.1.1),(x.1.1,x.2.2.2)),x.2.1.2,x.2.2.1),
     fun a => ((a.1.2.1,a.1.1.1),(a.1.1.2,a.2.1),(a.2.2,a.1.2.2)),fun _ => rfl,fun _ => rfl⟩
  have ne : (fun a : (A × A) × (A × A) => (wire a.1 : K) * wire a.2) ≠ 0 := by
    intro h
    let i := Classical.arbitrary A
    have m := congrFun h ((i,i),(i,i))
    simp [wire] at m
  have H := (((wireTable P p y A).pair (wireTable P p z A) wire_ne wire_ne).pair
    (wireTable P y z A) ne wire_ne).relabel e
  simp only [add_mul]
  apply (table₃ P _ p y z).unique
  apply H.as _ (fun _ => rfl)
  intro s a b
  simp only [e,Equiv.coe_fn_mk,View.pair,v₂,v₃,Prod.ext_iff]
  tauto

end Twist
end PrimeBounds
