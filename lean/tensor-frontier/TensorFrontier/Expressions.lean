import TensorFrontier.OrbitCircuits

/-!
# Expressions with named indices

Free names stand for row and column values. Summing out a name
introduces a pattern vertex. On the skew side arbitrary products are
replaced by multiplication by entries, and on the formula side each sum
uses one unit of the remaining depth budget.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Sym

abbrev Assign (n : ℕ) := Name n → Fin n
abbrev Term (F : Type) [Field F] (n : ℕ) := Assign n → R F n

open MvPolynomial
variable {n : ℕ} {F : Type} [Field F] {π ρ : Γ n}
  {S T U : Finset (Name n)} {m : Model} {k b : ℕ}
variable {i j : Name n} {f g : Term F n} {p q : R F n}

def entry (F : Type) [Field F] (i j : Name n) : Term F n :=
  fun a => X (a i,a j)

def collect (i : Name n) (f : Term F n) : Term F n :=
  fun a => ∑ z : Fin n, f (Function.update a i z)

inductive Expr (m : Model) : ℕ → Finset (Name n) → Term F n → Prop
  | const (k : ℕ) (S : Finset (Name n)) (c : F) : Expr m k S (fun _ => C c)
  | add {k : ℕ} {S : Finset (Name n)} {f g : Term F n} : Expr m k S f → Expr m k S g → Expr m k S (f+g)
  | scale {k : ℕ} {S : Finset (Name n)} {f : Term F n} (c : F) : Expr m k S f → Expr m k S (fun a => C c * f a)
  | mul {k : ℕ} {S : Finset (Name n)} {f g : Term F n} : m ≠ .abp → Expr m k S f → Expr m k S g → Expr m k S (f*g)
  | times {k : ℕ} {S : Finset (Name n)} {f : Term F n} {i j : Name n} : i ∈ S → j ∈ S → i.1 = false → j.1 = true →
      Expr m k S f → Expr m k S (f * entry F i j)
  | change {k : ℕ} {S T : Finset (Name n)} {f : Term F n} (e : Name n → Name n) : (∀ i, (e i).1 = i.1) →
      (∀ i ∈ S, e i ∈ T) → Expr m k S f → Expr m k T (fun a => f (a ∘ e))
  | bind {k : ℕ} {S : Finset (Name n)} {i : Name n} {f : Term F n} : i ∉ S → (m = .formula → 0 < k) → (m ≠ .formula → S.card ≤ k) →
      Expr m (if m = .formula then k-1 else k) (insert i S) f → Expr m k S (collect i f)

def Acts (π : Γ n) (a : Assign n) : Assign n := fun i => π i.1 (a i)

def init (n : ℕ) : Assign n := Prod.snd

namespace Expr

theorem local_eq (h : Expr m k S f) {a d : Assign n} (same : ∀ i ∈ S, a i = d i) :
    f a = f d := by
  induction h generalizing a d with
  | const => rfl
  | add _ _ i j => exact congrArg₂ (· + ·) (i same) (j same)
  | scale _ _ i => exact congrArg (_ * ·) (i same)
  | mul _ _ _ i j => exact congrArg₂ (· * ·) (i same) (j same)
  | times l r _ _ _ i => simp only [Pi.mul_apply,entry,i same,same _ l,same _ r]
  | change e _ sub _ i => exact i fun _ hi => same _ (sub _ hi)
  | @bind k S i f _ _ _ _ ih =>
    apply sum_congr rfl
    intro z _
    apply ih
    intro j hj
    by_cases e : j = i
    · simp [e]
    simp [e,same j ((mem_insert.mp hj).resolve_left e)]

theorem equivariant (h : Expr m k S f) (π : Γ n) (a : Assign n) :
    f (Acts π a) = (moves F n).move π (f a) := by
  induction h generalizing a with
  | const => simp [moves]
  | add _ _ i j => simp only [Pi.add_apply,i,j,moves,map_add]
  | scale _ _ i => simp only [i,moves,map_mul,rename_C]
  | mul _ _ _ i j => simp only [Pi.mul_apply,i,j,moves,map_mul]
  | times _ _ row col _ i =>
    simp only [Pi.mul_apply,entry,i,moves,map_mul,rename_X,Acts,atCell,row,col]
  | @change k S T f e same _ _ ih =>
    have eq : Acts π a ∘ e = Acts π (a ∘ e) := by
      funext j
      simp [Acts,same]
    change f (Acts π a ∘ e) = _
    rw [eq,ih]
  | @bind k S i f _ _ _ _ ih =>
    unfold collect
    change _ = rename (atCell π) _
    rw [map_sum]
    refine (Equiv.sum_comp (π i.1) _).symm.trans ?_
    apply sum_congr rfl
    intro z _
    have eq : Function.update (Acts π a) i (π i.1 z) =
        Acts π (Function.update a i z) := by
      funext j
      by_cases e : j = i <;> simp [e,Acts]
    rw [eq,ih]
    rfl

theorem larger (h : Expr m k S f) {l} (le : k ≤ l) : Expr m l S f := by
  induction h generalizing l with
  | const => exact .const ..
  | add _ _ i j => exact .add (i le) (j le)
  | scale c _ i => exact .scale c (i le)
  | mul no _ _ i j => exact .mul no (i le) (j le)
  | times a b c d _ i => exact .times a b c d (i le)
  | change e i u _ j => exact .change e i u (j le)
  | bind no hk w _ i =>
    exact .bind no (fun e => (hk e).trans_le le) (fun e => (w e).trans le)
      (i (by split <;> omega))

theorem more (h : Expr m k S f) (sub : S ⊆ T) : Expr m k T f :=
  .change id (fun _ => rfl) (fun _ => @sub _) h

end Expr

def Described (m : Model) (k : ℕ) (S : Finset (Name n)) (p : R F n) :=
  ∃ f : Term F n, Expr m k S f ∧ f (init n) = p

namespace Described

theorem const (m : Model) (k : ℕ) (S : Finset (Name n)) (c : F) :
    Described m k S (C c) := ⟨_,.const k S c,rfl⟩

theorem one : Described m k S (1 : R F n) := by
  simpa using const m k S (1:F)

theorem zero : Described m k S (0 : R F n) := by
  simpa using const m k S (0:F)

theorem supports (h : Described m k S p) : (moves F n).Supports S p := by
  obtain ⟨f,h,rfl⟩ := h
  intro π hp
  rw [← h.equivariant]
  exact h.local_eq fun i hi => congrArg Prod.snd (hp _ hi)

theorem extend (h : Described m k S p) {l} (le : k ≤ l) (sub : S ⊆ T) :
    Described m l T p := by
  obtain ⟨f,h,e⟩ := h
  exact ⟨f,(h.larger le).more sub,e⟩

theorem add (u : Described m k S p) (v : Described m k S q) :
    Described m k S (p+q) := by
  obtain ⟨f,h,rfl⟩ := u
  obtain ⟨g,i,rfl⟩ := v
  exact ⟨_,.add h i,rfl⟩

theorem scale (u : Described m k S p) (c : F) : Described m k S (C c * p) := by
  obtain ⟨f,h,rfl⟩ := u
  exact ⟨_,.scale c h,rfl⟩

theorem mul (u : Described m k S p) (v : Described m k S q) (no : m ≠ .abp) :
    Described m k S (p*q) := by
  obtain ⟨f,h,rfl⟩ := u
  obtain ⟨g,i,rfl⟩ := v
  exact ⟨_,.mul no h i,rfl⟩

theorem times (u : Described m k S p) {z : Cell n}
    (x : (false,z.1) ∈ S) (y : (true,z.2) ∈ S) : Described m k S (p * X z) := by
  obtain ⟨f,h,rfl⟩ := u
  exact ⟨_,.times x y rfl rfl h,rfl⟩

end Described


end TensorFrontier.Hom.Sym
