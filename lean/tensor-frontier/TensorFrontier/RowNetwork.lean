import TensorFrontier.RowInterpolation

/-!
# Rectangular symmetric circuits with an explicit count of gates and wires

We use the simple-wire subclass of the circuits in §2.2 of Dawar, Pago
and Seppelt, arXiv:2502.06740. There is one input gate per used label.
The set of inputs and the set of internal children are kept separately
at each internal gate. Strictly increasing levels enforce acyclicity,
and the only gate with no parent is the output.
-/
noncomputable section
open Finset Equiv MvPolynomial
open scoped Classical BigOperators
namespace TensorFrontier.Counting

variable {n m : ℕ}


abbrev Label (n m : ℕ) := ℚ ⊕ Cell n m

def readLabel : Label n m → Rect n m := Sum.elim C X

def relabel (π : Moves n m) : Perm (Label n m) :=
  sumCongr (Equiv.refl ℚ) (prodCongr π.1 π.2)

structure Network (n m : ℕ) (G : Type) where
  root : G
  times : G → Bool
  inputs : G → Finset (Label n m)
  children : G → Finset G
  level : G → ℕ
  earlier : ∀ g h, h ∈ children g → level h < level g
  rooted : ∀ h, h ≠ root ↔ ∃ g, h ∈ children g
  val : G → Rect n m
  computes : ∀ g, val g =
    if times g then (∏ a ∈ inputs g, readLabel a) * ∏ h ∈ children g, val h
    else (∑ a ∈ inputs g, readLabel a) + ∑ h ∈ children g, val h

namespace Network
variable {G : Type} (D : Network n m G)

def Extends (π : Moves n m) (e : Perm G) :=
  e D.root = D.root ∧ (∀ g, D.times (e g) = D.times g) ∧
  (∀ g, D.inputs (e g) = (D.inputs g).image (relabel π)) ∧
  (∀ g, D.children (e g) = (D.children g).image e)

def Rigid := ∀ π, ∃! e, D.Extends π e

def Distinct :=
  ∀ g h, D.times g = D.times h → D.inputs g = D.inputs h →
    D.children g = D.children h → g = h

theorem rigid_of_distinct (hd : D.Distinct)
    (he : ∀ π, ∃ e, D.Extends π e) : D.Rigid := by
  intro π
  obtain ⟨e,he⟩ := he π
  refine ⟨e,he,?_⟩
  intro f hf
  ext g
  induction eq : D.level g using Nat.strong_induction_on generalizing g with
  | h d ih =>
    refine hd _ _ ((hf.2.1 g).trans (he.2.1 g).symm)
      ((hf.2.2.1 g).trans (he.2.2.1 g).symm) ?_
    rw [hf.2.2.2,he.2.2.2]
    exact image_congr (fun h hh => ih (D.level h) (eq ▸ D.earlier g h hh) h rfl)

variable [Fintype G]

def labels := univ.biUnion D.inputs

def wires := ∑ g, ((D.inputs g).card + (D.children g).card)

def size := Fintype.card G + D.labels.card + D.wires

def OrbitLE (b : ℕ) :=
  (∀ e : Moves n m → Perm G, (∀ π, D.Extends π (e π)) →
    ∀ g, (univ.image (fun π => e π g)).card ≤ b) ∧
  (∀ a ∈ D.labels, (univ.image (fun π => relabel π a)).card ≤ b)

theorem orbit_size (h : D.Rigid) : D.OrbitLE D.size := by
  constructor
  · intro e _ g
    exact (card_le_univ _).trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
  · intro a ha
    have sub : (univ.image (fun π => relabel π a)) ⊆ D.labels := by
      obtain ⟨g,_,hg⟩ := mem_biUnion.mp ha
      intro x hx
      obtain ⟨π,_,rfl⟩ := mem_image.mp hx
      obtain ⟨e,he,-⟩ := h π
      refine mem_biUnion.mpr ⟨e g, mem_univ _,?_⟩
      rw [he.2.2.1]
      exact mem_image_of_mem _ hg
    exact (card_le_card sub).trans ((Nat.le_add_left ..).trans (Nat.le_add_right ..))

theorem size_bound (w : ℕ) (hw : ∀ g, (D.inputs g).card ≤ w) :
    D.size ≤ Fintype.card G * (1 + 2*w + Fintype.card G) := by
  have e : D.labels.card ≤ Fintype.card G * w := by
    refine card_biUnion_le.trans ?_
    simpa using sum_le_sum (s := univ) (fun x _ => hw x)
  have f : D.wires ≤ Fintype.card G * (w + Fintype.card G) := by
    simpa [wires] using sum_le_sum (s := univ)
      (fun x _ => Nat.add_le_add (hw x) (card_le_univ (D.children x)))
  unfold size
  nlinarith

end Network

def SymmetricLE (b : ℕ) (p : Rect n m) : Prop :=
  ∃ (G : Type) (_ : Fintype G) (D : Network n m G),
    D.val D.root = p ∧ D.Rigid ∧ D.size ≤ b ∧ D.OrbitLE b

theorem symmetric_of_size {G : Type} [Fintype G] (D : Network n m G)
    {p : Rect n m} {b : ℕ} (eq : D.val D.root = p) (h : D.Rigid)
    (le : D.size ≤ b) : SymmetricLE b p :=
  ⟨G,inferInstance,D,eq,h,le,
    fun e he g => ((D.orbit_size h).1 e he g).trans le,
    fun a ha => ((D.orbit_size h).2 a ha).trans le⟩

end TensorFrontier.Counting
