import TensorFrontier.GateSupports
import TensorFrontier.Arithmetic

/-!
# Matrix-symmetric circuits, formulas and skew circuits

Compare Dwivedi, Pago and Seppelt, arXiv:2601.09343, Definitions 2.1–2.3.
We store only internal gates. Wires from the input with a given label
are recorded by their multiplicities. For every permutation of the two
sorts we require an extension to an automorphism fixing the output.
The lower bounds allow any choice of such extensions. They do not
require uniqueness or group laws for those choices.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Sym

open MvPolynomial
variable {n : ℕ} {F : Type} [Field F] {π ρ : Γ n}
  {S T U : Finset (Name n)} {m : Model} {k b : ℕ}

abbrev Cell (n : ℕ) := Fin n × Fin n
abbrev R (F : Type) [Field F] (n : ℕ) := MvPolynomial (Cell n) F
abbrev Input (F : Type) (n : ℕ) := F ⊕ Cell n
abbrev Data (F : Type) [Field F] (n : ℕ) := Multiset (R F n) × Multiset (R F n)

def atCell (π : Γ n) (z : Cell n) : Cell n := (π false z.1,π true z.2)

def moves (F : Type) [Field F] (n : ℕ) : Action n (R F n) where
  move π p := rename (atCell π) p
  one p := by rw [show atCell (1 : Γ n) = id from rfl,rename_id];rfl
  mul π ρ p := by rw [rename_rename];rfl

def Action.pair {α : Type} (A : Action n α) : Action n (α × α) where
  move π x := (A.move π x.1,A.move π x.2)
  one x := by simp only [A.one]
  mul π ρ x := by simp only [A.mul]

theorem Action.pair_witness {α : Type} {A : Action n α} {x y : α}
    (h : A.Distinguishable k x) (h' : A.Distinguishable k y) :
    A.pair.Distinguishable k (x,y) := by
  intro π e
  by_cases hx : A.move π x = x
  · have hy : A.move π y ≠ y := fun he => e (Prod.ext hx he)
    obtain ⟨S,w,sep⟩ := h' π hy
    exact ⟨S,w,fun σ τ a b eq => sep σ τ a b (congrArg Prod.snd eq)⟩
  obtain ⟨S,w,sep⟩ := h π hx
  exact ⟨S,w,fun σ τ a b eq => sep σ τ a b (congrArg Prod.fst eq)⟩

abbrev act (F : Type) [Field F] (n : ℕ) : Action n (Data F n) :=
  (moves F n).bag.pair

def leaf : Input F n → R F n := Sum.elim C X
def change (π : Γ n) : Input F n → Input F n := Sum.map id (atCell π)

theorem leaf_move (π : Γ n) (v : Input F n) :
    leaf (change π v) = (moves F n).move π (leaf v) := by
  cases v <;> simp [leaf,change,moves]

theorem input_small (v : Input F n) : (moves F n).Small 2 (leaf v) := by
  cases v with
  | inl c => exact ⟨∅,by simp,fun _ _ => by simp [moves,leaf]⟩
  | inr z =>
    refine ⟨{(false,z.1),(true,z.2)},(card_insert_le ..).trans (by simp),?_⟩
    intro π hp
    have e : atCell π z = z := Prod.ext
      (congrArg (fun t : Name n => t.2) (hp (false,z.1) (by simp)))
      (congrArg (fun t : Name n => t.2) (hp (true,z.2) (by simp)))
    simp [leaf,moves,e]

def combine (product : Bool) (p : Data F n) : R F n :=
  if product then p.1.prod * p.2.prod else p.1.sum + p.2.sum

theorem combine_move (π : Γ n) (u : Bool) (p : Data F n) :
    (moves F n).move π (combine u p) = combine u ((act F n).move π p) := by
  cases u <;> simp [moves,combine,map_multiset_prod,map_multiset_sum,act,
    Action.pair,Action.bag]

structure DAG (F : Type) [Field F] (n : ℕ) where
  G : Type
  [finite : Fintype G]
  root : G
  level : G → ℕ
  op : G → Bool
  inputs : G → Multiset (Input F n)
  children : G → Multiset G
  earlier : ∀ g, ∀ h ∈ children g, level h < level g
  val : G → R F n
  computes : ∀ g, val g = combine (op g) ((inputs g).map leaf,(children g).map val)
  lift : Γ n → Equiv.Perm G
  output : ∀ π, lift π root = root
  op_eq : ∀ π g, op (lift π g) = op g
  inputs_eq : ∀ π g, inputs (lift π g) = (inputs g).map (change π)
  children_eq : ∀ π g, children (lift π g) = (children g).map (lift π)

attribute [instance] DAG.finite

namespace DAG
variable (D : DAG F n)

def Formula := (∀ g, (D.inputs g).Nodup ∧ (D.children g).Nodup) ∧
  ∀ g h w, w ∈ D.children g → w ∈ D.children h → g = h

def Skew := ∀ g, D.op g = true → (D.children g).card ≤ 1

def Kind (m : Model) := (m = .formula → D.Formula) ∧ (m = .abp → D.Skew)

def SmallOrbits (s : ℕ) :=
  ∀ g, (univ.image (fun π => D.lift π g)).card ≤ s

def data (g : D.G) : Data F n :=
  ((D.inputs g).map leaf,(D.children g).map D.val)

theorem eq (g : D.G) : D.val g = combine (D.op g) (D.data g) := D.computes g

theorem induction {p : D.G → Prop} (step : ∀ g, (∀ h ∈ D.children g, p h) → p g)
    (g : D.G) : p g := by
  suffices ∀ l : ℕ, ∀ g, D.level g < l → p g from this _ g (Nat.lt_succ_self _)
  intro l
  induction l with
  | zero => intro g h;omega
  | succ l ih =>
    intro g hg
    exact step g fun h hh => ih h ((D.earlier g h hh).trans_le (by omega))

theorem data_move (π : Γ n) (g : D.G) :
    D.data (D.lift π g) = (act F n).move π (D.data g) := by
  induction g using D.induction with
  | step g ih =>
    unfold data
    rw [D.inputs_eq,D.children_eq]
    apply Prod.ext
    · change Multiset.map leaf _ = Multiset.map ((moves F n).move π) _
      rw [Multiset.map_map,Multiset.map_map]
      exact Multiset.map_congr rfl (fun i _ => leaf_move π i)
    · change Multiset.map D.val _ = Multiset.map ((moves F n).move π) _
      rw [Multiset.map_map,Multiset.map_map]
      apply Multiset.map_congr rfl
      intro h hh
      simp only [Function.comp_apply,D.eq,D.op_eq,ih h hh,combine_move]

theorem val_move (π : Γ n) (g : D.G) :
    D.val (D.lift π g) = (moves F n).move π (D.val g) := by
  rw [D.eq,D.op_eq,D.data_move,D.eq g,combine_move]

end DAG

def Symmetric (m : Model) (p : ∀ n, R F n) :=
  ∃ s, OAI.Computability.VPVNP.PolynomiallyBounded s ∧
    ∀ n, ∃ D : DAG F n, D.Kind m ∧ D.SmallOrbits (s n) ∧ D.val D.root = p n


end TensorFrontier.Hom.Sym
