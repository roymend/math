import TensorFrontier.RectRoll

/-! # Bounded supports at every depth of the restricted circuit -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Rectangular

namespace Restriction
open TensorFrontier.Hom.Sym (Name Γ R Expr Term Assign init collect Described ix Fixes moves)
open MvPolynomial
variable {n m d k : ℕ} {F : Type} [Field F]

open _root_.TensorFrontier.Hom.Rectangular.Tree

theorem fits {A : Type} (u : Layer A d) : ∃ s, Fits u s := by
  induction d with
  | zero => exact ⟨_,fits_tip u⟩
  | succ d ih =>
    obtain ⟨o,l⟩ := u
    choose b h using ih
    exact ⟨_,fits_fork o l fun x hx => (h x).mono
      (le_sup (f := b) (Multiset.mem_toFinset.mpr hx))⟩

def Local (k : ℕ) (v : Vertex (Alphabet F n m)) :=
  ∃ S : Finset (Name (n+m)), S.card ≤ k ∧ ∀ p q : Moves n m,
    (∀ j ∈ S, ix (lift p) j = ix (lift q) j) →
    relabel (change p) v = relabel (change q) v

theorem local_input (x : Source F n m) :
    Local (k+2) (n := n) (m := m) ⟨d,pad d x⟩ := by
  rcases x with c|⟨i,j⟩
  · refine ⟨∅,by simp,fun p q _ => congrArg (Sigma.mk d) ?_⟩
    rw [pad_move,pad_move]
    rfl
  refine ⟨{(false,i),(true,j)},(card_insert_le ..).trans (by simp),fun p q h =>
    congrArg (Sigma.mk d) ?_⟩
  have e : Sym.atCell (lift p) (i,j) = Sym.atCell (lift q) (i,j) := Prod.ext
    (congrArg (fun x : Name (n+m) => x.2) (h (false,i) (by simp)))
    (congrArg (fun x : Name (n+m) => x.2) (h (true,j) (by simp)))
  rw [pad_move,pad_move,Sym.change,Sym.change,Sum.map_inr,Sum.map_inr,e]

variable {D : Sym.DAG F (n+m)}

theorem local_gate (h : Labeled D k) (g : D.G) :
    Local (k+2) (n := n) (m := m) ⟨d,roll D d g⟩ := by
  obtain ⟨S,b,c⟩ := h g
  refine ⟨S,b.trans (Nat.le_add_right ..),fun p q t => congrArg (Sigma.mk d) ?_⟩
  rw [roll_move,roll_move,c _ _ t]

def Occurs (D : Sym.DAG F (n+m)) (v : Vertex (Alphabet F n m)) :=
  (∃ d x, v = ⟨d,pad d x⟩) ∨ ∃ d g, v = ⟨d,roll D d g⟩

theorem along {u v : Vertex (Alphabet F n m)} (a : Occurs D u) (b : v ∈ kids u) :
    Occurs D v := by
  rcases a with ⟨_|d,x,rfl⟩|⟨_|d,g,rfl⟩
  · simp [kids] at b
  · change v ∈ ({pad d x} : Multiset (Layer (Alphabet F n m) d)).map (Sigma.mk d) at b
    simp only [Multiset.map_singleton,Multiset.mem_singleton] at b
    exact .inl ⟨d,x,b⟩
  · simp [kids] at b
  change v ∈ ((D.inputs g).map (pad d) + (D.children g).map (roll D d)).map (Sigma.mk d) at b
  obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp b
  rcases Multiset.mem_add.mp hy with t|t <;> obtain ⟨z,_,rfl⟩ := Multiset.mem_map.mp t
  · exact .inl ⟨d,z,rfl⟩
  exact .inr ⟨d,z,rfl⟩

theorem everywhere {S s} (h : Labeled D k)
    (a : Frame (⟨d,roll D d D.root⟩ : Vertex (Alphabet F n m)) S s) :
    ∀ v ∈ S, Local (k+2) v := by
  intro v t
  have e := a.down (P := Occurs D) (.inr ⟨d,D.root,rfl⟩) (fun _ _ u _ b => along u b) v t
  rcases e with ⟨l,x,rfl⟩|⟨l,g,rfl⟩
  · exact local_input x
  exact local_gate h g

end Restriction

end TensorFrontier.Hom.Rectangular
