/- Adapted from Wang, Cao, Li and Gao, MechMath/tensor-rank,
revision 021c79dad1d3eed98fb30111c1b64e96103529db,
OddCycleTarget/CliqueCoordinates.lean. Apache-2.0.
Modified for TensorFrontier and the pinned OpenAI and Lemmata sources.
See THIRD_PARTY.md. -/
import OAI.LinearAlgebra.SpectralBooks.PortGraph.PortWiringClass
import TensorFrontier.Rank

/-!
# The tensor of any loopless graph is a product of wires

We keep the original parties, including any isolated vertices.
The same bijection will be used both for a complete graph and for
the complement of a cycle.
-/
noncomputable section
open Finset OAI.LinearAlgebra.SpectralBooks SiteTensor
open scoped BigOperators NNReal Classical
namespace TensorFrontier.GraphPrice

variable {n d : ℕ} {F : Type*} [Field F]


abbrev body {V : Type} [Fintype V] {L : V → Type} [∀ i, Fintype (L i)]
    (T : ArrayTensor F L) : Raw.{0} V F := ⟨L,inferInstance,T⟩

variable (E : Fin n → Fin n → Prop)
    (sym : ∀ i j, E i j → E j i) (ir : ∀ i, ¬ E i i)

abbrev Edge := (i : Fin n) × {j : Fin n // i < j ∧ E i j}
def ports : PortGraph (Fin n) (Edge E) := ⟨fun e => e.1,fun e => e.2.1⟩

def neighbor {i : Fin n} : (ports E).Port i → {j // E i j}
  | ⟨(⟨a,⟨b,h⟩⟩,false),e⟩ => ⟨b,by change a = i at e; subst i; exact h.2⟩
  | ⟨(⟨a,⟨b,h⟩⟩,true),e⟩ => ⟨a,by change b = i at e; subst i; exact sym a b h.2⟩

def port (i : Fin n) (j : {j // E i j}) : (ports E).Port i :=
  if h : i < j.1 then ⟨(⟨i,⟨j.1,h,j.2⟩⟩,false),rfl⟩
  else ⟨(⟨j.1,⟨i,lt_of_le_of_ne (le_of_not_gt h) (fun e => ir i (Eq.mp (congrArg (E i) e) j.2)),
    sym i j.1 j.2⟩⟩,true),rfl⟩

def portEquiv (i : Fin n) : (ports E).Port i ≃ {j // E i j} where
  toFun := neighbor E sym
  invFun := port E sym ir i
  left_inv := by
    rintro ⟨⟨⟨a,⟨b,h,e⟩⟩,t⟩,hit⟩
    cases t with
    | false =>
      change a = i at hit
      subst i
      simp [neighbor,port,h]
    | true =>
      change b = i at hit
      subst i
      simp [neighbor,port,not_lt_of_ge h.le]
  right_inv := by
    rintro ⟨j,hj⟩
    by_cases h : i < j <;> simp [port,neighbor,h]

def stateEquiv (d : ℕ) (i : Fin n) : Leg E d i ≃ (ports E).State (fun _ => Fin d) i :=
  Equiv.arrowCongr (portEquiv E sym ir i).symm (Equiv.refl _)

variable [NeZero n] (F)
def wire (d : ℕ) (i j : Fin n) : TensorClass.{0} (Fin n) F :=
  ofRaw ((Raw.diagonal (Fin 2) F (Fin d)).group ![i,j])

def product (d : ℕ) : TensorClass.{0} (Fin n) F :=
  ∏ i : Fin n, ∏ j ∈ univ.filter (fun j => i < j ∧ E i j), wire F d i j

include ir in
theorem class_product (d : ℕ) :
    ofRaw (body (graphTensor F E sym d)) = product F E d := by
  calc
    _ = ofRaw ((ports E).rawWiring F (fun _ => Fin d)) := by
      apply ofRaw_eq_iff.mpr
      apply Raw.reindex_equivalent (stateEquiv E sym ir d)
      intro x
      let compatible := ∀ (i j : Fin n) (h : E i j), x i ⟨j,h⟩ = x j ⟨i,sym i j h⟩
      let wired := ∀ e : Edge E, x e.1 ⟨e.2.1,e.2.2.2⟩ =
        x e.2.1 ⟨e.1,sym _ _ e.2.2.2⟩
      have hw : compatible ↔ wired := by
        constructor
        · intro h e
          exact h _ _ e.2.2.2
        · intro h i j hij
          rcases lt_trichotomy i j with l | rfl | l
          · exact h ⟨i,⟨j,l,hij⟩⟩
          · exact (ir i hij).elim
          · exact (h ⟨j,⟨i,l,sym i j hij⟩⟩).symm
      have hr : (∀ e : Edge E,
          stateEquiv E sym ir d ((ports E).tail e) (x _) ⟨(e,false),rfl⟩ =
            stateEquiv E sym ir d ((ports E).head e) (x _) ⟨(e,true),rfl⟩) ↔ wired := by
        apply forall_congr'
        rintro ⟨i,⟨j,hij,h⟩⟩
        rfl
      dsimp only [body,graphTensor,PortGraph.rawWiring,PortGraph.wiring]
      by_cases hc : compatible
      · rw [ite_eq_left hc]
        split
        · rfl
        · next bad => exact (bad (hr.mpr (hw.mp hc))).elim
      · rw [ite_eq_right hc]
        split
        · next h => exact (hc (hw.mpr (hr.mp h))).elim
        · rfl
    _ = _ := by
      rw [PortGraph.ofRaw_rawWiring, Fintype.prod_sigma]
      apply prod_congr rfl
      intro i _
      exact (prod_subtype (univ.filter fun j => i < j ∧ E i j)
        (fun j => by simp) (fun j => wire F d i j)).symm

end TensorFrontier.GraphPrice
