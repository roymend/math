import TensorFrontier.ReservedSlots

/-!
# Types seen on the exterior

There is an exterior representative of every type. Moreover
the exterior multiplicity of a large type is at least the cutoff.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj.Saturated

namespace Side
variable {X Y : Type} [Fintype X] {M : X → Y → Bool} {k q : ℕ} (A : Side M k q)

def pos (i : Fin k) (u : Fin q) := A.site (i,some u)
def ref (i : Fin k) := A.site (i,none)
def active := univ.image (fun z : Fin k × Fin q => A.pos z.1 z.2)
def Out (x : X) := x ∉ A.active

theorem pos_eq {i j : Fin k} {u v : Fin q} :
    A.pos i u = A.pos j v ↔ i = j ∧ u = v := by simp [pos]

@[simp] theorem pos_ref (i j : Fin k) (u : Fin q) : A.pos i u ≠ A.ref j := by
  simp [pos,ref]

theorem outside_ref (i) : A.Out (A.ref i) := by simp [Out,active]
theorem inside (i u) : A.pos i u ∈ A.active := mem_image.mpr ⟨(i,u),mem_univ _,rfl⟩

theorem ref_type (i) : M (A.ref i) = M A.pair.base := by
  rw [ref,A.initial]
  simp

theorem pos_type (i u) :
    M (A.pos i u) = if u = A.seed then M A.pair.alt else M A.pair.base := by
  simp [pos,A.initial]

theorem original {x : X} (a : x ∈ A.active) :
    M x = M A.pair.base ∨ M x = M A.pair.alt := by
  obtain ⟨⟨i,u⟩,_,rfl⟩ := mem_image.mp a
  rw [A.pos_type]
  split <;> simp

theorem active_large {x : X} (a : x ∈ A.active) : A.cutoff ≤ mass M x := by
  rcases A.original a with e|e
  · rw [mass_eq M e]
    exact A.pair.first
  · rw [mass_eq M e]
    exact A.pair.second

theorem fewer : A.active.card < reserve k q := by
  have b : A.active.card ≤ Fintype.card (Fin k × Fin q) :=
    card_image_le.trans_eq card_univ
  simp only [Fintype.card_prod,Fintype.card_fin] at b
  rw [reserve,Nat.mul_succ]
  omega

def rest (x : X) := (univ.filter fun a => M a = M x) \ A.active

theorem many {x : X} (big : A.cutoff ≤ mass M x) : A.cutoff < (A.rest x).card := by
  have t := A.pair.gap x big
  have r : mass M x - A.active.card ≤ (A.rest x).card := le_card_sdiff _ _
  have f := A.fewer
  omega

theorem exterior (x : X) : ∃ y, A.Out y ∧ M y = M x := by
  by_cases h : x ∈ A.active
  · obtain ⟨y,hy⟩ := card_pos.mp ((Nat.zero_le _).trans_lt (A.many (A.active_large h)))
    obtain ⟨t,a⟩ := mem_sdiff.mp hy
    exact ⟨y,a,(mem_filter.mp t).2⟩
  exact ⟨x,h,rfl⟩

omit [Fintype X] in
theorem ext [Fintype Y] (B : Side (Function.swap M) k q) {x y : X}
    (e : ∀ z, B.Out z → M x z = M y z) : M x = M y := by
  funext z
  obtain ⟨u,hu,t⟩ := B.exterior z
  exact (congrFun t x).symm.trans ((e _ hu).trans (congrFun t y))

end Side

end TensorFrontier.Hom.Inj.Saturated
