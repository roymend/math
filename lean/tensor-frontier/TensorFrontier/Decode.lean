import TensorFrontier.ColoredPolynomial
import TensorFrontier.BundlePrice

/-!
# Decoding the legs from the letters of one transversal

Each atom has the same number W of incidences. Thus a word of
length W aᵢ in alphabet t supplies exactly the required labels at i.
-/
noncomputable section
open Finset MvPolynomial OAI OAI.Hierarchy OAI.Computability.VPVNP
open OAI.Computability.BorderVNP ABPFirstCut
open scoped Classical BigOperators
namespace TensorFrontier.Robust

variable {k q n s t d r c L W Q : ℕ} {F K I H σ : Type} [Field F] [Field K]

open Placement

abbrev Atom (a : Fin k → ℕ) := Σ i, Fin (a i)

theorem atom_count (a : Fin k → ℕ) : Fintype.card (Atom a) = ∑ i, a i := by
  simp [Atom,Fintype.card_sigma]

abbrev vertex {a : Fin k → ℕ} (i : Ends (Atom a) c) := (tail i).1

def region (r : ℕ) (a : Fin k → ℕ) (x : Atom a) := blockOf r x.1

def Decodes (A : Finset (Word k q)) (v : I → Fin k) (read : I → Fin q → Fin t) : Prop :=
  ∀ y : I → Fin t, ∃ x ∈ A, ∀ i, read i (x (v i)) = y i

abbrev Address (a : Fin k → ℕ) (c : ℕ) (i : Fin k) := Fin (a i) × Atom a × Fin c × Bool

theorem decode {A : Finset (Word k q)} {a : Fin k → ℕ} (ht : 0 < t)
    (size : W = 2*c*Fintype.card (Atom a)) (box : Covers A (t^W) a) :
    ∃ read : Ends (Atom a) c → Fin q → Fin t, Decodes A vertex read := by
  obtain ⟨f,hf⟩ := box
  let e (i : Fin k) : (Address a c i → Fin t) ≃ Fin ((t^W)^a i) :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,← pow_mul,size]
      simp only [Address,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
      congr 1
      ring)
  let g (i : Fin k) (z : Fin q) :=
    if h : f i z < (t^W)^a i then (e i).symm ⟨f i z,h⟩ else fun _ => (⟨0,ht⟩ : Fin t)
  refine ⟨fun p z => g (vertex p) z ((tail p).2,(facing p).2),?_⟩
  intro y
  let row (i : Fin k) (u : Address a c i) := y (facing.symm (⟨i,u.1⟩,u.2))
  obtain ⟨x,hx,h⟩ := hf (fun i => (e i (row i)).val) (fun _ => Fin.isLt _)
  have ok (i : Fin k) : g i (x i) = row i := by
    unfold g
    simp [h]
  refine ⟨x,hx,fun p => ?_⟩
  dsimp only
  rw [ok]
  change y (facing.symm (facing p)) = y p
  rw [Equiv.symm_apply_apply]


end TensorFrontier.Robust
