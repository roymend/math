import TensorFrontier.Display

/-! # Gluing pairwise consistent local indices without multiplicity -/
noncomputable section
open Finset MvPolynomial OAI OAI.Hierarchy OAI.Computability.VPVNP
open scoped Classical BigOperators
namespace TensorFrontier.Clique
variable {F : Type} [Field F] {n k d q : ℕ}
  {S T : Finset (Fin n)} {i j : Fin n}
variable {G : IncidenceGraph} {f : G.TableVar q ↪ Fin n}
  {a b : G.E → Fin q} {u v : G.V}

theorem agree_on {p : G.TableVar q} (eq : p = G.tableIndex a p.1)
    {e : G.E} (h : G.left e = p.1 ∨ G.right e = p.1) :
    read p e = some (a e) :=
  (congrArg (fun t => read t e) eq).trans (index_read h)

theorem is_index {p : G.TableVar q}
    (h : ∀ e, G.left e = p.1 ∨ G.right e = p.1 → read p e = some (a e)) :
    p = G.tableIndex a p.1 := by
  rcases p with ⟨v,t⟩
  change (⟨v,t⟩ : G.TableVar q) = ⟨v,fun e : G.Incident v => a e.val⟩
  congr 1
  funext e
  have hi := h e.val e.property
  simpa [read,e.property] using hi

theorem Good.glue (h : Good f S) (count : S.card = Fintype.card G.V) :
    ∃ a, S = display f a := by
  obtain ⟨t,ht,pair⟩ := h.label
  let site (i : ↥S) := (t i).1
  have inj : Function.Injective site := by
    intro i j eq
    obtain ⟨b,l,r⟩ := pair i j
    have same : t i = t j := l.trans ((congrArg (G.tableIndex b) eq).trans r.symm)
    exact Subtype.ext ((ht i).symm.trans ((congrArg f same).trans (ht j)))
  have bij := (Fintype.bijective_iff_injective_and_card site).mpr
    ⟨inj,by rw [Fintype.card_coe,count]⟩
  let g := Equiv.ofBijective site bij
  let atLeft (e) := g.symm (G.left e)
  have left (e) : G.left e = (t (atLeft e)).1 := (g.apply_symm_apply _).symm
  have defined (e : G.E) : ∃ y, read (t (atLeft e)) e = some y := by
    obtain ⟨b,u,_⟩ := pair (atLeft e) (atLeft e)
    exact ⟨_,agree_on u (Or.inl (left e))⟩
  choose a ha using defined
  have label (i) : t i = G.tableIndex a (t i).1 := by
    apply is_index
    intro e h
    obtain ⟨b,l,r⟩ := pair i (atLeft e)
    exact (agree_on l h).trans
      ((agree_on r (Or.inl (left e))).symm.trans (ha e))
  have sub : S ⊆ display f a := by
    intro x hx
    let i : ↥S := ⟨x,hx⟩
    exact shown.mpr ⟨_,(congrArg f (label i).symm).trans (ht i)⟩
  exact ⟨a,eq_of_subset_of_card_le sub (by rw [display_size,count])⟩

theorem display_good (f : G.TableVar q ↪ Fin n) (a) : Good f (display f a) :=
  ⟨fun _ h => ⟨a,h⟩,fun _ h => ⟨a,(mem_pairs.mp h).1,(mem_pairs.mp h).2.1⟩⟩

end TensorFrontier.Clique
