import TensorFrontier.LayerOperations
import TensorFrontier.StepCost

/-!
# An equivariant table for each set of boundary assignments

The assignments are arbitrary, so repeated host positions are allowed.
Every table has at most n to the power of the number of its indices
many entries. Private copies inside a formula use the ancestor indices.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Sym

open MvPolynomial
variable {n : ℕ} {F : Type} [Field F] {π ρ : Γ n}
  {m : Model} {k b : ℕ}
open Pattern
variable {P : Pattern} {A B W Y U : Finset P.V}
    {w d : ℕ} {x : P.V}

def sortOf (P : Pattern) : P.V → Bool := Sum.elim (fun _ => false) (fun _ => true)

def permute (U : Finset P.V) (π : Γ n) : Equiv.Perm (Val U n) where
  toFun f v := π (sortOf P v.val) (f v)
  invFun f v := (π (sortOf P v.val)).symm (f v)
  left_inv f := by funext v; simp
  right_inv f := by funext v; simp

abbrev keys (n : ℕ) (A : Finset P.V) : Indices n where
  I := Val A n
  move := permute A
  addr :=
    { C := Unit
      I := Option A
      color := fun _ => ()
      code := fun s i => i.map (fun x => (sortOf P x.val,s x))
      stable := by simp
      rename := by rintro π s (_|i) <;> rfl
      faithful := by
        intro g h _ e
        funext x
        exact congrArg Prod.snd (Option.some.inj (e (some x))) }

def price (n d : ℕ) := (n+1)^d

theorem price_pos (n d : ℕ) : 1 ≤ price n d :=
  Nat.one_le_pow _ _ (Nat.succ_pos _)

theorem keys_bound (n : ℕ) (bd : A.card ≤ d) : (keys n A).Bounded (price n d) := by
  apply Indices.bound
  change Fintype.card (A → Fin n) ≤ _
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
  exact (Nat.pow_le_pow_left (Nat.le_succ n) _).trans (Nat.pow_le_pow_right (by omega) bd)

theorem permute_extend (π : Γ n) (i : Fin n) (g : Val A n) :
    extend (x := x) (π (sortOf P x) i) (permute A π g) =
    permute (insert x A) π (extend i g) := by
  funext v
  by_cases h : v.val ∈ A
  · simp [extend,permute,h]
  have eq := (mem_insert.mp v.property).resolve_right h
  simpa [extend,permute,h] using congrArg (fun y => π (sortOf P y) i) eq.symm

theorem Provides.drop (no : x ∉ A) {f : Val (insert x A) n → R F n}
    (cap : (keys n A).Bounded w)
    (h : Provides m w (keys n (insert x A)) f) :
    Provides m w (keys n A) (fun s => ∑ i : Fin n, f (extend i s)) :=
  h.sum_fiber cap (extendEq no) (fun π => π (sortOf P x)) (permute_extend (x := x))

def restrict (sub : B ⊆ A) (s : Val A n) : Val B n :=
  fun v => s ⟨v.1,sub v.2⟩

def table (F : Type) [Field F] (U A : Finset P.V) (f : P.V → Fin n) (s : Val A n) :=
  value F U (fill f s)

theorem Provides.restrict (sub : B ⊆ A) (once : m = .formula → B = A)
    (bd : boundary U ⊆ B) (cap : (keys n A).Bounded w) {f : P.V → Fin n}
    (h : Provides m w (keys n B) (table F U B f)) :
    Provides m w (keys n A) (table F U A f) := by
  have inj (e : m = .formula) : Function.Injective (Sym.restrict (n := n) sub) := by
    obtain rfl := once e
    exact fun _ _ he => he
  have eq : table F U A f = table F U B f ∘ Sym.restrict sub := by
    funext s
    apply value_congr
    intro v hv
    rw [fill_in _ _ (sub (bd hv)),fill_in _ _ (bd hv)]
    rfl
  rw [eq]
  apply h.pull cap _ (fun _ _ => rfl) inj
  intro s
  refine ⟨fun x => fill f s x.1,?_⟩
  funext v
  exact fill_in _ _ v.2

theorem Provides.edges {f : P.V → Fin n} {L : Finset P.E} {p : Val A n → R F n}
    (cap : (keys n A).Bounded w) (ends : ∀ e ∈ L, P.Lend e ∈ A ∧ P.Rend e ∈ A)
    (h : Provides m w (keys n A) p) :
    Provides m w (keys n A) (fun s => p s * mon F (fill f s) L) := by
  induction L using Finset.induction_on with
  | empty => simpa [mon] using h
  | @insert e L no ih =>
    obtain ⟨left,right⟩ := ends _ (mem_insert_self ..)
    let z (s : Val A n) : Input F n :=
      .inr (s ⟨P.Lend e,left⟩,s ⟨P.Rend e,right⟩)
    have old := ih fun _ a => ends _ (mem_insert_of_mem a)
    have T := old.times cap z (fun _ _ => rfl)
    convert T using 1
    funext s
    rw [mon,prod_insert no,mul_comm (X _),← mul_assoc,fill_in _ _ left,fill_in _ _ right]
    rfl


end TensorFrontier.Hom.Sym
