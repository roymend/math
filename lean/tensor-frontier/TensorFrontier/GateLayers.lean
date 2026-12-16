import TensorFrontier.Addresses

/-!
# Equivariant tables of gates

A table has distinct output gates indexed by a finite set with a
specified permutation for each matrix symmetry. New rows of gates
will be appended using the old outputs as children. Formula branches
keep their own copy of a gate. Orbit bounds concern each gate
separately and impose no bound on the number of tables.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Sym

open MvPolynomial
variable {n : ℕ} {F : Type} [Field F] {π ρ : Γ n}
  {S T U : Finset (Name n)} {m : Model} {k b : ℕ}

structure Indices (n : ℕ) where
  I : Type
  [finite : Fintype I]
  move : Γ n → Equiv.Perm I
  addr : Address n move

attribute [instance] Indices.finite

def limit (n : ℕ) {G : Type} (lift : Γ n → Equiv.Perm G) (w : ℕ) :=
  ∀ g : G, (univ.image (fun π => lift π g)).card ≤ w

def Indices.Bounded (I : Indices n) (w : ℕ) := limit n I.move w

theorem Indices.bound {I : Indices n} (w : ℕ) (h : Fintype.card I.I ≤ w) :
    I.Bounded w := fun _ => (card_le_univ _).trans h

abbrev Indices.point (n : ℕ) : Indices n where
  I := Unit
  move _ := 1
  addr := Address.trivial n

abbrev Indices.plus (I J : Indices n) : Indices n where
  I := I.I ⊕ J.I
  move π := Equiv.sumCongr (I.move π) (J.move π)
  addr := I.addr.plus J.addr

variable {w : ℕ} {I J : Indices n} {p : I.I → R F n} {q : J.I → R F n}

theorem limit_plus {G H : Type} {L : Γ n → Equiv.Perm G} {M : Γ n → Equiv.Perm H}
    (l : limit n L w) (r : limit n M w) :
    limit n (fun π => Equiv.sumCongr (L π) (M π)) w := by
  let _ : DecidableEq (G ⊕ H) := fun a b => Classical.propDecidable (a = b)
  rintro (x|y)
  · have t : (univ.image (fun π => Equiv.sumCongr (L π) (M π) (.inl x))) =
        (univ.image (fun π => L π x)).image (Sum.inl : G → G ⊕ H) := by
      rw [image_image]
      rfl
    exact (congrArg card t).le.trans (card_image_le.trans (l x))
  · have t : (univ.image (fun π => Equiv.sumCongr (L π) (M π) (.inr y))) =
        (univ.image (fun π => M π y)).image (Sum.inr : H → G ⊕ H) := by
      rw [image_image]
      rfl
    exact (congrArg card t).le.trans (card_image_le.trans (r y))

structure Layer (m : Model) (I J : Indices n) (p : I.I → R F n) (q : J.I → R F n) where
  product : Bool
  inputs : J.I → Multiset (Input F n)
  wires : J.I → Multiset I.I
  sparse : ∀ j, (inputs j).card ≤ 1
  cover : ∀ i, ∃ j, i ∈ wires j
  computes : ∀ j, q j = combine product ((inputs j).map leaf,(wires j).map p)
  inputs_eq : ∀ π j, inputs (J.move π j) = (inputs j).map (change π)
  wires_eq : ∀ π j, wires (J.move π j) = (wires j).map (I.move π)
  skew : m = .abp → product = true → ∀ j, (wires j).card ≤ 1
  nodup : m = .formula → ∀ j, (inputs j).Nodup ∧ (wires j).Nodup
  single : m = .formula → ∀ j j' i, i ∈ wires j → i ∈ wires j' → j = j'

structure Sheet (m : Model) (w : ℕ) (I : Indices n) (p : I.I → R F n) where
  G : Type
  [finite : Fintype G]
  level : G → ℕ
  op : G → Bool
  inputs : G → Multiset (Input F n)
  children : G → Multiset G
  earlier : ∀ g, ∀ h ∈ children g, level h < level g
  val : G → R F n
  computes : ∀ g, val g = combine (op g) ((inputs g).map leaf,(children g).map val)
  lift : Γ n → Equiv.Perm G
  op_eq : ∀ π g, op (lift π g) = op g
  inputs_eq : ∀ π g, inputs (lift π g) = (inputs g).map (change π)
  children_eq : ∀ π g, children (lift π g) = (children g).map (lift π)
  port : I.I → G
  fresh : ∀ i g, port i ∉ children g
  inj : Function.Injective port
  read : ∀ i, val (port i) = p i
  send : ∀ π i, lift π (port i) = port (I.move π i)
  skew : m = .abp → ∀ g, op g = true → (children g).card ≤ 1
  nodup : m = .formula → ∀ g, (inputs g).Nodup ∧ (children g).Nodup
  single : m = .formula → ∀ g h z, z ∈ children g → z ∈ children h → g = h
  bounded : limit n lift w
  addr : Address n lift
  sparse : ∀ g, (inputs g).card ≤ 1
  uses : ∀ g, (∃ i, g = port i) ∨ ∃ h, g ∈ children h

attribute [instance] Sheet.finite

def Provides (m : Model) (w : ℕ) (I : Indices n) (p : I.I → R F n) :=
  Nonempty (Sheet m w I p)

def DAG.Rooted (D : DAG F n) :=
  (∀ h, D.root ∉ D.children h) ∧ (∀ g, g = D.root ∨ ∃ h, g ∈ D.children h)

def DAG.Sparse (D : DAG F n) := ∀ g, (D.inputs g).card ≤ 1

theorem Provides.addressed [Unique I.I] (h : Provides m w I p) (i : I.I) :
    ∃ D : DAG F n, D.Kind m ∧ D.SmallOrbits w ∧ D.val D.root = p i ∧
      D.Rooted ∧ D.Sparse ∧ Nonempty (Address n D.lift) := by
  obtain ⟨A⟩ := h
  let D : DAG F n :=
    { G := A.G
      root := A.port i
      level := A.level
      op := A.op
      inputs := A.inputs
      children := A.children
      earlier := A.earlier
      val := A.val
      computes := A.computes
      lift := A.lift
      output := fun π => (A.send π i).trans (congrArg A.port (Subsingleton.elim _ i))
      op_eq := A.op_eq
      inputs_eq := A.inputs_eq
      children_eq := A.children_eq }
  refine ⟨D,⟨fun f => ⟨A.nodup f,A.single f⟩,A.skew⟩,A.bounded,A.read i,
    ⟨A.fresh i,?_⟩,A.sparse,⟨A.addr⟩⟩
  intro g
  rcases A.uses g with ⟨j,e⟩|e
  · exact Or.inl (e.trans (congrArg A.port (Subsingleton.elim _ i)))
  · exact Or.inr e

theorem Provides.finish [Unique I.I] (h : Provides m w I p) (i : I.I) :
    ∃ D : DAG F n, D.Kind m ∧ D.SmallOrbits w ∧ D.val D.root = p i := by
  obtain ⟨D,kind,b,eq,_⟩ := h.addressed i
  exact ⟨D,kind,b,eq⟩

theorem Provides.const (m : Model) (h : I.Bounded w) (c : F) :
    Provides m w I (fun _ => C c) := by
  refine ⟨{
    G := I.I
    level := fun _ => 0
    op := fun _ => false
    inputs := fun _ => {.inl c}
    children := fun _ => 0
    val := fun _ => C c
    lift := I.move
    port := id
    inj := Function.injective_id
    bounded := h
    addr := I.addr
    sparse := by simp
    uses := fun g => Or.inl ⟨g,rfl⟩
    earlier := by simp
    computes := by simp [combine,leaf]
    op_eq := by simp
    inputs_eq := by simp [change]
    children_eq := by simp
    fresh := by simp
    read := by simp
    send := by simp
    skew := by simp
    nodup := by simp
    single := by simp }⟩


end TensorFrontier.Hom.Sym
