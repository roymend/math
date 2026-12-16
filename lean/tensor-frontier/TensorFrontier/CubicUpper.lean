import TensorFrontier.Numbering
import TensorFrontier.PriceSpace
import TensorFrontier.ActualMass

/-!
# Spectral upper bound on the replacement graph

The edge length representation from the spectral theorem and the
quadratic mass bound are proved in the same library as the odd-cycle
result. No conjectural sharpness of the CAT(0) relaxation is used.
-/
noncomputable section
open Finset
open scoped BigOperators Classical
namespace TensorFrontier.Cubic

variable {V W : Type} {d : V → V → ℝ} {u v x y z P Q : V}

namespace Network
variable (G : Network V)

variable [Fintype V] {n : ℕ}

open GraphPrice OAI.LinearAlgebra.SpectralBooks SiteTensor

variable (F : Type*) [Field F]

def tensor (e : Fin n ≃ V) := graphTensor F (G.edge e) (G.edge_sym e) 2

def exponent (e : Fin n ≃ V) := (G.tensor F e).exponent 2

theorem realization [Nontrivial (Fin n)] (simple : G.Simple) (e : Fin n ≃ V) :
    ∃ d, CAT d ∧ G.exponent F e = G.score d := by
  have : NeZero n := ⟨(Fin.pos_iff_nonempty.mpr inferInstance).ne'⟩
  obtain ⟨φ,hφ⟩ := graph_max F (G.edge e) (G.edge_sym e) (G.edge_ir e) (d := 2) le_rfl
  obtain ⟨X,mX,Q,f,hX,dist_eq,_⟩ := placement φ
  let := mX
  let D := rawWireDistance φ 1
  have cfg : CAT D :=
    ⟨actual_mass φ,X,mX,f,arc_length hX,fun _ _ => (dist_eq ..).symm⟩
  exact ⟨_,relabel e cfg,hφ.trans (G.edge_sum simple e cfg.valid).symm⟩

theorem exponent_le [Nonempty V] (e : Fin n ≃ V × Node) : G.inflate.exponent F e ≤ G.result := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have : Nontrivial (Fin n) := ⟨⟨e.symm (v,.terminal 0),e.symm (v,.terminal 1),
    fun eq => by have := e.symm.injective eq;simp at this⟩⟩
  obtain ⟨D,h,hD⟩ := G.inflate.realization F G.simple e
  exact hD.trans_le (G.upper D h.valid)

end Network

end TensorFrontier.Cubic
