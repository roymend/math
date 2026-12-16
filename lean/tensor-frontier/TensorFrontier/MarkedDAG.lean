import TensorFrontier.GateLayers
import TensorFrontier.Marker

/-!
# Attaching addresses without changing the output

Each original gate has a raw copy, followed by a sum gate adding the
zero markers for its address. Edges between original gates pass through
these sums. Each marker is a product of inputs only.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Sym


open MvPolynomial
variable {n w : ℕ} {F : Type} [Field F] {m : Model}

namespace Marked
variable {G I : Type}

abbrev Node (G I : Type) := G ⊕ G ⊕ (G × I)
def raw (g : G) : Node G I := .inl g
def wrap (g : G) : Node G I := .inr (.inl g)
def mark (g : G) (i : I) : Node G I := .inr (.inr (g,i))

def send (e : Equiv.Perm G) : Equiv.Perm (Node G I) :=
  Equiv.sumCongr e (Equiv.sumCongr e (Equiv.prodCongr e (Equiv.refl _)))

@[simp] theorem send_raw (e : Equiv.Perm G) (g : G) : send e (raw (I := I) g) = raw (e g) := rfl
@[simp] theorem send_wrap (e : Equiv.Perm G) (g : G) : send e (wrap (I := I) g) = wrap (e g) := rfl
@[simp] theorem send_mark (e : Equiv.Perm G) (g : G) (i : I) :
    send e (mark g i) = mark (e g) i := rfl

variable [Fintype I]
variable (D : DAG F n) (A : Address n D.lift)

def level : Node D.G I → ℕ :=
  Sum.elim (fun g => 2*D.level g + 1) (Sum.elim (fun g => 2*D.level g + 2) (fun _ => 0))

def op : Node D.G I → Bool :=
  Sum.elim D.op (Sum.elim (fun _ => false) (fun _ => true))

def inputs : Node D.G A.I → Multiset (Input F n) :=
  Sum.elim D.inputs (Sum.elim (fun _ => 0)
    (fun z => Marker.stamp F (A.color z.1) z.2 (A.code z.1 z.2)))

def children : Node D.G I → Multiset (Node D.G I) :=
  Sum.elim (fun g => (D.children g).map wrap)
    (Sum.elim (fun g => raw g ::ₘ univ.val.map (mark g)) (fun _ => 0))

def val : Node D.G I → R F n :=
  Sum.elim D.val (Sum.elim D.val (fun _ => 0))

theorem raw_children (g : D.G) {z : Node D.G I} :
    z ∈ children D (raw g) ↔ ∃ y ∈ D.children g, wrap y = z := Multiset.mem_map

theorem wrap_children (g : D.G) {z : Node D.G I} :
    z ∈ children D (wrap g) ↔ z = raw g ∨ ∃ i, z = mark g i := by
  change z ∈ raw g ::ₘ univ.val.map (mark g) ↔ _
  simp only [Multiset.mem_cons,Multiset.mem_map,mem_val,mem_univ,true_and]
  exact or_congr Iff.rfl (exists_congr fun i => eq_comm)

theorem earlier (g : Node D.G I) : ∀ z ∈ children D g, level D z < level D g := by
  rintro z hz
  rcases g with g|g|⟨g,i⟩
  · obtain ⟨h,hh,rfl⟩ := (raw_children D g).mp hz
    change 2*D.level h + 2 < 2*D.level g + 1
    have := D.earlier g h hh
    omega
  · rcases (wrap_children D g).mp hz with rfl|⟨j,rfl⟩
    · exact Nat.lt_succ_self _
    · exact Nat.succ_pos _
  · exact (Multiset.notMem_zero _ hz).elim

theorem computes (z : Node D.G A.I) :
    val D z = combine (op D z) ((inputs D A z).map leaf,(children D z).map (val D)) := by
  rcases z with g|g|⟨g,i⟩
  · change D.val g =
      combine (D.op g) ((D.inputs g).map leaf,((D.children g).map wrap).map (val D (I := A.I)))
    rw [Multiset.map_map]
    exact D.computes g
  · change D.val g = combine false ((0 : Multiset (Input F n)).map leaf,
      (raw g ::ₘ univ.val.map (mark g)).map (val D (I := A.I)))
    simp [combine,Multiset.map_map,Function.comp_def,mark,raw,val]
  · simp [val,op,inputs,Marker.stamp,combine,leaf]

def gates : DAG F n :=
  { G := Node D.G A.I
    root := wrap D.root
    level := level D
    op := op D
    inputs := inputs D A
    children := children D
    earlier := earlier D
    val := val D
    computes := computes D A
    lift := fun π => send (D.lift π)
    output := by intro π;rw [send_wrap,D.output]
    op_eq := by
      rintro π (g|g|⟨g,i⟩)
      · exact D.op_eq π g
      · rfl
      · rfl
    inputs_eq := by
      rintro π (g|g|⟨g,i⟩)
      · exact D.inputs_eq π g
      · exact (Multiset.map_zero _).symm
      · change Marker.stamp F (A.color (D.lift π g)) i (A.code (D.lift π g) i) =
          (Marker.stamp F (A.color g) i (A.code g i)).map (change π)
        rw [A.stable,A.rename,Marker.move]
    children_eq := by
      rintro π (g|g|⟨g,i⟩)
      · change (D.children (D.lift π g)).map wrap =
          ((D.children g).map wrap).map (send (I := A.I) (D.lift π))
        rw [D.children_eq,Multiset.map_map,Multiset.map_map]
        rfl
      · change raw (D.lift π g) ::ₘ univ.val.map (mark (D.lift π g)) =
          (raw g ::ₘ univ.val.map (mark g)).map (send (I := A.I) (D.lift π))
        rw [Multiset.map_cons,Multiset.map_map]
        rfl
      · exact (Multiset.map_zero _).symm }

end Marked

end TensorFrontier.Hom.Sym
