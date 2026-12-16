import TensorFrontier.Track

/-!
# An edge-minimal horizontal linkage preserving vertical connectivity

Every edge outside the vertical sets becomes essential. Removing
one such edge exposes a separator of order less than the number of
horizontal rows. We use qualitative bounds throughout.
-/
noncomputable section
open Finset
open scoped Classical
namespace TensorFrontier.Route
variable {V : Type} {E D : V → V → Prop} {U A B S T L R : Finset V}
  {x y z : V} {k n : ℕ}
variable {h d r m N : ℕ} {I J : Type}

structure Columns (E : V → V → Prop) (U : Finset V) (J : Type) where
  bag : J → Finset V
  inside : ∀ j, bag j ⊆ U
  solid : ∀ j, Solid E (bag j)
  sep : ∀ ⦃i j x⦄, x ∈ bag i → x ∈ bag j → i = j

def Bundle.columns (p : Bundle E U A B J) : Columns E U J :=
  ⟨p.bag,fun i => (p.ok i).inside,fun i => (p.ok i).solid,p.sep⟩

def Columns.sub (p : Columns E U J) (f : I → J) (hf : Function.Injective f) :
    Columns E U I := ⟨p.bag ∘ f,fun i => p.inside (f i),fun i => p.solid (f i),
      fun _ _ _ h g => hf (p.sep h g)⟩

def Columns.Shared (p : Columns E U J) (x y : V) := ∃ j, x ∈ p.bag j ∧ y ∈ p.bag j

def clip (D : V → V → Prop) (x y a b : V) :=
  D a b ∧ ¬ ((a = x ∧ b = y) ∨ (a = y ∧ b = x))

theorem Sym.clip (s : Sym D) (x y : V) : Sym (Route.clip D x y) := by
  rintro a b ⟨e,n⟩
  exact ⟨s e,by tauto⟩

theorem Reach.local_map (p : Reach E U x y)
    (e : ∀ ⦃a⦄, a ∈ U → ∀ ⦃b⦄, b ∈ U → E a b → D a b) : Reach D U x y := by
  induction p with
  | stay h => exact .stay h
  | step hx r q ih => exact .step hx (e hx q.first r) ih

structure Preserves (p : Columns E U J) (D : V → V → Prop) : Prop where
  sym : Sym D
  sub : ∀ ⦃a b⦄, D a b → E a b
  solid : ∀ j, Solid D (p.bag j)

variable {p : Columns E U J}

theorem Preserves.drop (q : Preserves p D) (n : ¬p.Shared x y) :
    Preserves p (clip D x y) := by
  refine ⟨q.sym.clip x y,fun _ _ e => q.sub e.1,?_⟩
  intro j a ha b hb
  refine (q.solid j ha hb).local_map ?_
  intro u hu v hv e
  refine ⟨e,?_⟩
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact n ⟨j,hu,hv⟩
  · exact n ⟨j,hv,hu⟩

structure Critical (p : Columns E U J) (A B : Finset V) (h : ℕ) (D : V → V → Prop) : Prop
    extends Preserves p D where
  needed : ∀ ⦃x y⦄, D x y → ¬ p.Shared x y → ¬ Linked (clip D x y) U A B h

def edges [Fintype V] (E : V → V → Prop) :=
  (univ : Finset (V × V)).filter fun e => E e.1 e.2

theorem minimum [Fintype V] (s : Sym E) (p : Columns E U J) (q : Linked E U A B h) :
    ∃ D, Critical p A B h D ∧ Nonempty (Rails D U A B h) := by
  have sol : ∃ n, ∃ D, Preserves p D ∧ Linked D U A B h ∧ (edges D).card = n :=
    ⟨_,E,⟨s,fun _ _ e => e,p.solid⟩,q,rfl⟩
  obtain ⟨D,l,r,e⟩ := Nat.find_spec sol
  refine ⟨D,⟨l,?_⟩,rails r⟩
  intro x y a n f
  have small : edges (clip D x y) ⊂ edges D := by
    refine ⟨fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩,?_⟩
    intro sub
    have i : (x,y) ∈ edges D := mem_filter.mpr ⟨mem_univ _,a⟩
    exact (mem_filter.mp (sub i)).2.2 (Or.inl ⟨rfl,rfl⟩)
  exact (card_lt_card small).not_ge (e.le.trans
    (Nat.find_min' sol ⟨_,l.drop n,f,rfl⟩))

end TensorFrontier.Route
