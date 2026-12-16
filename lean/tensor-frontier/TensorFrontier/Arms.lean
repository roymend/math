import TensorFrontier.Within

/-!
# A shortest arm and its incidence profile

Each arm connects the chosen hub to one end of an edge between
branch sets. Count that external edge once at its attachment. This
convention treats zero-length arms and coincident attachments as well.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom
namespace Pattern
variable {P : Pattern}

def load (L : Finset P.E) (y v : P.V) :=
  P.hits L v + if y=v then 1 else 0

structure Arm (A : Finset P.V) (x y : P.V) (L : Finset P.E) : Prop where
  start : load L y x = 1
  other : ∀ v, x ≠ v → 0 < load L y v → load L y v = 2
  path : ∀ v, 0 < load L y v → Joined A x v ∧ Joined A v y ∧
    distance A x v + distance A v y ≤ distance A x y

variable {A : Finset P.V} {x y z : P.V} {n : ℕ} {L : Finset P.E}

theorem Arm.inside (h : Arm A x y L) {v} (hv : 0 < load L y v) : v ∈ A :=
  (h.path _ hv).1.shortest.finish

theorem Arm.ends (h : Arm A x y L) {e} (he : e ∈ L) :
    P.Lend e ∈ A ∧ P.Rend e ∈ A := by
  obtain ⟨hl,hr⟩ := hit_of he
  exact ⟨h.inside (hl.trans_le (Nat.le_add_right ..)),h.inside (hr.trans_le (Nat.le_add_right ..))⟩

theorem Arm.zero (h : x ∈ A) : Arm A x x ∅ := by
  constructor
  · simp [load]
  · intro v ne
    simp [load,ne]
  · intro v hv
    have e : x=v := by by_contra no; simp [load,no] at hv
    subst v
    have w := Way.stay h
    exact ⟨⟨_,w⟩,⟨_,w⟩,by have := w.bound; omega⟩

theorem Arm.extend {e : P.E} (hx : x ∈ A) (edge : P.Between e x z)
    (tail : Arm A z y L) (eq : distance A x y = distance A z y + 1) :
    Arm A x y ({e} ∪ L) := by
  have off : load L y x = 0 := by
    by_contra! no
    have d := (tail.path _ (Nat.pos_of_ne_zero no)).2.2
    omega
  have ne : e ∉ L := by
    intro he
    have pos := hits_pos.mpr ⟨e,he,(edge.ends (z := x)).mpr (Or.inl rfl)⟩
    unfold load at off
    omega
  have formula (v : P.V) : load ({e} ∪ L) y v =
      (if x=v then 1 else 0) + (if z=v then 1 else 0) + load L y v := by
    rw [load,hits_union (disjoint_singleton_left.mpr ne),edge.hits,load,add_assoc]
  have back (v) (h : x ≠ v) (p : 0 < load ({e} ∪ L) y v) : 0 < load L y v := by
    by_cases hz : z=v
    · subst v; rw [tail.start]; decide
    · rw [formula] at p; simpa [h,hz] using p
  refine ⟨by rw [formula]; simp [edge.ne.symm,off],?_,?_⟩
  · intro v h p
    by_cases hz : z=v
    · subst v
      rw [formula]; simp [h,tail.start]
    · rw [formula]; simp [h,hz,tail.other v hz (back v h p)]
  · intro v p
    by_cases h : x=v
    · subst v
      have vx : Joined A x x := ⟨_,Way.stay hx⟩
      have zy := (tail.path z (by rw [tail.start]; decide)).2.1
      have w : Way A x y _ := .step hx ⟨e,edge⟩ zy.shortest
      exact ⟨vx,⟨_,w⟩,by have := (Way.stay hx).bound; omega⟩
    obtain ⟨l,r,d⟩ := tail.path _ (back _ h p)
    have w : Way A x v _ := .step hx ⟨e,edge⟩ l.shortest
    exact ⟨⟨_,w⟩,r,by have := w.bound; omega⟩

theorem Way.arm (w : Way A x y n) (h : n ≤ distance A x y) : ∃ L, Arm A x y L := by
  induction w with
  | stay hx => exact ⟨_,Arm.zero hx⟩
  | @step x z y m hx a wz ih =>
    have l := wz.bound
    have r := (Way.step hx a (show Joined A z y from ⟨m,wz⟩).shortest).bound
    obtain ⟨e,he⟩ := a
    obtain ⟨L,hl⟩ := ih (by omega)
    exact ⟨_,Arm.extend hx he hl (by omega)⟩

theorem Joined.arm (w : Joined A x y) : ∃ L, Arm A x y L := w.shortest.arm le_rfl

end Pattern
end TensorFrontier.Hom
