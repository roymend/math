import TensorFrontier.Clique

/-!
# The graph of compatible local assignments

A vertex of the host clique is a local assignment at one vertex
of a graph. Two vertices can be selected together precisely when
they occur in one global assignment. Pairwise agreement suffices
to reconstruct every edge label.
-/
noncomputable section
open Finset MvPolynomial OAI OAI.Hierarchy OAI.Computability.VPVNP
open scoped Classical BigOperators
namespace TensorFrontier.Clique
variable {F : Type} [Field F] {n k d q : ℕ}
  {S T : Finset (Fin n)} {i j : Fin n}
variable {G : IncidenceGraph} {f : G.TableVar q ↪ Fin n}
  {a b : G.E → Fin q} {u v : G.V}

def display (f : G.TableVar q ↪ Fin n) (a : G.E → Fin q) :=
  univ.image (fun v => f (G.tableIndex a v))

theorem shown : i ∈ display f a ↔ ∃ v, f (G.tableIndex a v) = i := by simp [display]

theorem place_inj (f : G.TableVar q ↪ Fin n) (a : G.E → Fin q) :
    Function.Injective fun v => f (G.tableIndex a v) :=
  fun _ _ e => congrArg Sigma.fst (f.injective e)

theorem display_size (f : G.TableVar q ↪ Fin n) (a : G.E → Fin q) :
    (display f a).card = Fintype.card G.V := by
  rw [display,card_image_of_injective _ (place_inj f a),card_univ]

def read (p : G.TableVar q) (e : G.E) : Option (Fin q) :=
  if h : G.left e = p.1 ∨ G.right e = p.1 then some (p.2 ⟨e,h⟩) else none

theorem index_read {e : G.E} (h : G.left e = v ∨ G.right e = v) :
    read (G.tableIndex a v) e = some (a e) := by
  simp [read,IncidenceGraph.tableIndex,h]

theorem display_inj (f : G.TableVar q ↪ Fin n) : Function.Injective (display f) := by
  intro a b eq
  funext e
  have i : f (G.tableIndex a (G.left e)) ∈ display f b := by
    rw [← eq];exact shown.mpr ⟨_,rfl⟩
  obtain ⟨v,h⟩ := shown.mp i
  have le : v = G.left e := congrArg Sigma.fst (f.injective h)
  subst v
  have u := congrArg (fun p => read (G := G) (q := q) p e) (f.injective h)
  exact Option.some.inj ((index_read (Or.inl rfl)).symm.trans (u.symm.trans (index_read (Or.inl rfl))))

def valid (f : G.TableVar q ↪ Fin n) (i : Fin n) := ∃ a, i ∈ display f a
def compatible (f : G.TableVar q ↪ Fin n) (i j : Fin n) :=
  ∃ a, i ∈ display f a ∧ j ∈ display f a

theorem valid.code (h : valid f i) : ∃ p, f p = i := by
  obtain ⟨a,h⟩ := h
  obtain ⟨v,hv⟩ := shown.mp h
  exact ⟨_,hv⟩

def Good (f : G.TableVar q ↪ Fin n) (S : Finset (Fin n)) :=
  (∀ i ∈ S, valid f i) ∧ ∀ z ∈ pairs S, compatible f z.1 z.2

theorem Good.pair (h : Good f S) (hi : i ∈ S) (hj : j ∈ S) :
    compatible f i j := by
  rcases lt_trichotomy i j with l|e|r
  · exact h.2 (i,j) (mem_pairs.mpr ⟨hi,hj,l⟩)
  · subst j
    obtain ⟨a,u⟩ := h.1 i hi
    exact ⟨a,u,u⟩
  obtain ⟨a,u,v⟩ := h.2 (j,i) (mem_pairs.mpr ⟨hj,hi,r⟩)
  exact ⟨a,v,u⟩

theorem displayed {p : G.TableVar q} (e : f p = i) (hi : i ∈ display f a) :
    p = G.tableIndex a p.1 := by
  obtain ⟨v,hv⟩ := shown.mp hi
  obtain rfl := f.injective (e.trans hv.symm)
  rfl

theorem Good.label (h : Good f S) :
    ∃ g : ↥S → G.TableVar q, (∀ i, f (g i) = i.val) ∧ ∀ i j, ∃ a,
      g i = G.tableIndex a (g i).1 ∧ g j = G.tableIndex a (g j).1 := by
  choose g hg using fun i : ↥S => (h.1 i.val i.property).code
  refine ⟨g,hg,?_⟩
  intro i j
  obtain ⟨a,hi,hj⟩ := h.pair i.property j.property
  exact ⟨a,displayed (hg i) hi,displayed (hg j) hj⟩

end TensorFrontier.Clique
