import TensorFrontier.Expressions
import TensorFrontier.Width

/-!
# Partially labelled homomorphism polynomials

Each endpoint is either a bound vertex or a free host name. Internal
vertices are required to occur. Width is certified in every ambient
graph containing this fragment, so that the certificate survives
identifying free names, splitting a product and binding a free name.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Sym

open MvPolynomial Pattern
variable {n : ℕ} {F : Type} [Field F] {π ρ : Γ n}
  {S T U : Finset (Name n)} {m : Model} {k b : ℕ}
variable {P : Pattern} {i j : Name n}

structure Fragment (n : ℕ) where
  V : Type
  E : Type
  [fv : Fintype V]
  [fe : Fintype E]
  color : V → Bool
  tip : E → Bool → V ⊕ Name n
  valid : ∀ e b, Sum.elim color Prod.fst (tip e b) = b
  live : ∀ v, ∃ e b, tip e b = .inl v

attribute [instance] Fragment.fv Fragment.fe

namespace Fragment
variable {D H : Fragment n}

variable (D) in
def term (F : Type) [Field F] : Term F n := fun a =>
  ∑ f : D.V → Fin n, ∏ e : D.E,
    X (Sum.elim f a (D.tip e false), Sum.elim f a (D.tip e true))

def Mentions (D : Fragment n) (i : Name n) :=
  ∃ e b, D.tip e b = .inr i

def Uses (D : Fragment n) (S : Finset (Name n)) :=
  ∀ i, D.Mentions i → i ∈ S

/-- Adjacencies at internal vertices must come from the fragment.
The names need not remain distinct. -/
def Covers (D : Fragment n) {P : Pattern} (f : D.V → P.V) (a : Name n → P.V) :=
  ∀ u v, P.Adj (f u) v →
    ∃ e b, D.tip e b = .inl u ∧ Sum.elim f a (D.tip e (!b)) = v

structure Bounded (D : Fragment n) (m : Model) (k : ℕ) (S : Finset (Name n)) : Prop where
  uses : D.Uses S
  plan : ∀ {P : Pattern} (f : D.V → P.V) (a : Name n → P.V), Function.Injective f →
    (∀ i, D.Mentions i → a i ∉ univ.image f) → D.Covers f a → P.Plan m k (univ.image f)

theorem Covers.neighbor {f : D.V → P.V} {a : Name n → P.V}
    (h : D.Covers f a) {v w : P.V} (hv : v ∈ univ.image f) (e : P.Adj v w) :
    w ∈ univ.image f ∨ ∃ i, D.Mentions i ∧ a i = w := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp hv
  obtain ⟨i,b,_,eq⟩ := h x w e
  cases ht : D.tip i (!b) with
  | inl y =>
    rw [ht] at eq
    exact Or.inl (mem_image.mpr ⟨y,mem_univ _,eq⟩)
  | inr z =>
    rw [ht] at eq
    exact Or.inr ⟨z,⟨i,!b,ht⟩,eq⟩

theorem Covers.boundary_le {f : D.V → P.V} {a : Name n → P.V}
    (h : D.Covers f a) (u : D.Uses S) :
    (boundary (univ.image f)).card ≤ S.card := by
  have sub : boundary (univ.image f) ⊆ S.image a := by
    intro v hv
    obtain ⟨out,w,hw,he⟩ := boundary_iff.mp hv
    obtain ⟨j,hj,e⟩ := (h.neighbor hw he.symm).resolve_left out
    exact mem_image.mpr ⟨j,u _ hj,e⟩
  exact (card_le_card sub).trans card_image_le

theorem Bounded.larger (h : D.Bounded m k S) {l : ℕ} (le : k ≤ l) :
    D.Bounded m l S :=
  ⟨h.uses,fun f a inj dis cov => (h.plan f a inj dis cov).larger le⟩

def unit (n : ℕ) : Fragment n where
  V := Empty
  E := Empty
  color := Empty.elim
  tip := Empty.elim
  valid := fun e => e.elim
  live := fun v => v.elim

def edge (i j : Name n) (r : i.1 = false) (c : j.1 = true) : Fragment n where
  V := Empty
  E := Unit
  color := Empty.elim
  tip _ b := .inr (if b then j else i)
  valid _ b := by cases b <;> simp [r,c]
  live := fun v => v.elim

@[simp] theorem unit_value : (unit n).term F = 1 := by
  funext a
  unfold term
  let _ : IsEmpty (unit n).V := inferInstanceAs (IsEmpty Empty)
  let _ : IsEmpty (unit n).E := inferInstanceAs (IsEmpty Empty)
  rw [Fintype.sum_unique,Finset.univ_eq_empty,prod_empty]
  rfl

@[simp] theorem edge_value (r : i.1 = false) (c : j.1 = true) :
    (edge i j r c).term F = entry F i j := by
  funext a
  unfold term
  let _ : IsEmpty (edge i j r c).V := inferInstanceAs (IsEmpty Empty)
  let _ : Unique (edge i j r c).E := inferInstanceAs (Unique Unit)
  rw [Fintype.sum_unique,Fintype.prod_unique]
  rfl

theorem empty_bound [IsEmpty D.V] (h : D.Uses S) : D.Bounded m k S := by
  refine ⟨h,?_⟩
  intro P f a inj dis cov
  simpa using (Plan.empty (P := P) (m := m) k)

theorem unit_bound : (unit n).Bounded m k S := by
  let _ : IsEmpty (unit n).V := inferInstanceAs (IsEmpty Empty)
  apply empty_bound
  rintro i ⟨e,_⟩
  exact Empty.elim e

theorem edge_bound (r : i.1 = false) (c : j.1 = true) (x : i ∈ S) (y : j ∈ S) :
    (edge i j r c).Bounded m k S := by
  let _ : IsEmpty (edge i j r c).V := inferInstanceAs (IsEmpty Empty)
  apply empty_bound
  rintro z ⟨e,b,eq⟩
  change Sum.inr (if b then j else i) = Sum.inr z at eq
  rw [← Sum.inr.inj eq]
  split <;> assumption

end Fragment

end TensorFrontier.Hom.Sym
