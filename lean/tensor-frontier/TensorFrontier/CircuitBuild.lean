import TensorFrontier.Machine

/-! # Realization by straight-line programs -/
noncomputable section
open OAI OAI.Hierarchy OAI.Computability.VPVNP
open Finset MvPolynomial
open scoped Classical BigOperators
namespace TensorFrontier
namespace Build
variable {F σ : Type} [Field F] {m : Model} {A B : Set (MvPolynomial σ F)}
  {p q : MvPolynomial σ F} {s t : ℕ}

namespace DAG

def reads {n : ℕ} (g : Program F σ n) (p : MvPolynomial σ F) :=
  ∃ a : Ref F σ n, a.read C X (g.run C X) = p

def holds (A : Set (MvPolynomial σ F)) (s : ℕ) :=
  ∃ n ≤ s, ∃ g : Program F σ n, ∀ p ∈ A, reads g p

theorem gate (op : BinOp) (h : holds A s) (l : ∀ {n} (g : Program F σ n),
    (∀ v ∈ A, reads g v) → reads g p) (r : ∀ {n} (g : Program F σ n),
    (∀ v ∈ A, reads g v) → reads g q) :
    holds (insert (op.apply p q) A) (s+3) := by
  obtain ⟨n,hn,g,hg⟩ := h
  obtain ⟨a,rfl⟩ := l g hg
  obtain ⟨b,rfl⟩ := r g hg
  refine ⟨n+1,by omega,g.snoc op a b,?_⟩
  intro v hv
  rcases Set.mem_insert_iff.mp hv with rfl|h
  · exact ⟨.gate (Fin.last n),by simp [Ref.read,Program.run]⟩
  obtain ⟨x,rfl⟩ := hg v h
  cases x with
  | const c => exact ⟨.const c,rfl⟩
  | var x => exact ⟨.var x,rfl⟩
  | gate i => exact ⟨.gate i.castSucc,by simp [Ref.read,Program.run]⟩

theorem scalar (c : F) (h : holds A s) : holds (insert (C c) A) s := by
  obtain ⟨n,hn,g,hg⟩ := h
  refine ⟨n,hn,g,?_⟩
  intro v hv
  rcases Set.mem_insert_iff.mp hv with rfl|h
  · exact ⟨.const c,rfl⟩
  · exact hg v h

def machine (F σ : Type) [Field F] : Machine F σ .circuit where
  Holds := holds
  start := ⟨0,by decide,.nil,by simp⟩
  mono := by
    rintro A B s t ⟨n,hn,g,hg⟩ sub le
    exact ⟨n,hn.trans le,g,fun p hp => hg p (sub hp)⟩
  one h := by simpa using scalar 1 h
  zero h := by simpa using scalar 0 h
  plus h l r := gate .add h (fun _ hg => hg _ l) (fun _ hg => hg _ r)
  minus h l r := gate .sub h (fun _ hg => hg _ l) (fun _ hg => hg _ r)
  times _ h l r := gate .mul h (fun _ hg => hg _ l) (fun _ hg => hg _ r)
  scale c h l := gate .mul h (fun _ hg => hg _ l) (fun _ _ => ⟨.const c,rfl⟩)
  var x h l := gate .mul h (fun _ hg => hg _ l) (fun _ _ => ⟨.var x,rfl⟩)

end DAG

theorem circuit (h : Build .circuit ∅ s p) : circuitSize p ≤ 2+3*s := by
  obtain ⟨n,hn,g,hg⟩ := (show DAG.holds {p} (2+3*s) from finish (DAG.machine F σ) h)
  obtain ⟨a,ha⟩ := hg p rfl
  exact circuitSize_le_iff.mpr ⟨n,hn,⟨g,a⟩,ha⟩

end Build
end TensorFrontier
