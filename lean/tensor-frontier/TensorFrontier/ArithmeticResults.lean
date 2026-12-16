import TensorFrontier.FlatExistence
import TensorFrontier.Recognition
import TensorFrontier.Separation
import TensorFrontier.ExplicitClique
import TensorFrontier.SubgraphClassification
import TensorFrontier.DeletionArithmetic

/-! # Arithmetic results with the Euclidean inputs discharged -/
open OAI.Computability.VPVNP Filter
namespace TensorFrontier.Results
open Hom Param
variable {F : Type} [Field F]

theorem clique_lower (F : Type) [Field F] (m : Model) (b : ℕ) :
    ∃ k, Clique.Lower F m k b :=
  Clique.slopes (State.all_flats F) m b

theorem clique_not_VFPT (F : Type) [Field F] : Clique.family F ∉ VFPT F :=
  Clique.not_mem (State.all_flats F)

theorem vfpt_lt_vw1 (F : Type) [Field F] : VFPT F ⊂ VW F 1 :=
  Clique.strict (State.all_flats F)

theorem vfptdeg_lt_vwdeg1 (F : Type) [Field F] : VFPTdeg F ⊂ VWdeg F 1 :=
  Clique.strict_deg (State.all_flats F)

theorem robust_clique (F : Type) [Field F] {k r : ℕ} {h b : ℝ} (hr : 2 ≤ r) (hk : r ≤ k)
    (hh : 0 < h) (hb : 0 ≤ b) (gap : b < h / Real.sqrt (8*(k ⌈/⌉ r:ℕ))) :
    Robust.Lower F k r h b :=
  Robust.robust (State.all_flats F) hr hk hh hb gap

theorem uncolored (F : Type) [Field F] {k r : ℕ} {h b : ℝ} (hr : 2 ≤ r) (hk : r ≤ k)
    (hb : 0 ≤ b) (gap : b < h / Real.sqrt (8*(k ⌈/⌉ r:ℕ))) (A : ℕ) :
    Rainbow.Lower F k r A h b :=
  Rainbow.uncolored (State.all_flats F) hr hk hb gap A

theorem vertex_edge (F : Type) [Field F] {k : ℕ} {h b : ℝ} (hk : 2 ≤ k)
    (hb : 0 ≤ b) (gap : b < h / Real.sqrt (8*(k ⌈/⌉ 2:ℕ))) (A : ℕ) :
    Rainbow.VertexLower F k A h b :=
  Rainbow.vertex_edge (State.all_flats F) hk hb gap A

theorem ordinary_clique (F : Type) [Field F] {k : ℕ} {b : ℝ} (hk : 2 ≤ k)
    (hb : 0 ≤ b) (gap : b < (k:ℝ) / Real.sqrt (8*(k ⌈/⌉ 2:ℕ))) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^b < circuitSize (Clique.poly F n k) :=
  Rainbow.ordinary_exact (State.all_flats F) hk hb gap

theorem explicit_clique (F : Type) [Field F] (b a : ℕ) :
    let k := 4*(b+1)^2
    ∀ᶠ n : ℕ in atTop, ∀ w : Finset (Fin n) → F, (∀ S, S.card = k → w S ≠ 0) →
      ¬ Model.circuit.border (Clique.deg k) (a*n^b) (Clique.weighted k w) :=
  Rainbow.explicit (State.all_flats F) b a

theorem separation_by_triangles (F : Type) [Field F] : VFPT F ⊂ VW F 1 :=
  Rainbow.separation (State.all_flats F)

variable [CharZero F] {P : Signed F} {δ : ℝ}

theorem subgraph_lower (F : Type) [Field F] [CharZero F] (p a b : ℕ) :
    ∃ K N, ∀ g ≥ N, ∀ (n m : ℕ) (G : Pattern) (c : F), c ≠ 0 →
      Inj.Simple G → G.l + g ≤ n → G.r + g ≤ m → n + m ≤ g^p →
      Inj.Matching G K → ¬ Model.circuit.border G.deg (a*(n+m)^b)
        (MvPolynomial.C c * Inj.poly G F n m) :=
  Inj.simple_lower (State.all_flats F) p a b

theorem subgraph_classification {I : Type} {P : Inj.Family I} {c : I → F}
    (M : Model) (gap : P.PowerGap) (hc : ∀ i, c i ≠ 0) :
    (P.Exact c M ↔ P.Bounded) ∧ (P.Border c M ↔ P.Bounded) :=
  Inj.Family.classification (State.all_flats F) M gap hc

theorem deletion_lower (F : Type) [Field F] [CharZero F] (D p a b : ℕ) :
    ∃ N, ∀ g ≥ N, ∀ (n m : ℕ) (M : Fin n → Fin m → Bool) (c : F), c ≠ 0 →
      (Inj.Saturated.types M).card ≤ D → n+m ≤ g^p → ¬ Inj.Saturated.Thin M g →
      ¬ Model.circuit.border (Inj.Saturated.degree M) (a*(n+m)^b)
        (MvPolynomial.C c * Inj.Saturated.polynomial M F) :=
  Inj.Saturated.lower (State.all_flats F) D p a b

theorem deletion_hardness {I : Type} {P : Inj.Saturated.Series I} {c : I → F}
    (M : Model) (few : P.FewTypes) (wide : P.Large) (hc : ∀ i, c i ≠ 0) :
    ¬ P.Exact c M ∧ ¬ P.Border c M :=
  Inj.Saturated.Series.hard (State.all_flats F) M few wide hc

theorem single (F : Type) [Field F] [CharZero F] (P : ℕ → Pattern) (m : Model)
    (dp : PolynomiallyBounded (fun n => (P n).deg)) :
    (Single.Exact F P m ↔ Single.Bounded P m) ∧
    (Single.Border F P m ↔ Single.Bounded P m) :=
  Single.classification (State.all_flats F) m dp

theorem single_symmetry (F : Type) [Field F] [CharZero F] (P : ℕ → Pattern) (m : Model)
    (dp : PolynomiallyBounded (fun n => (P n).deg)) :
    (Sym.RigidSymmetric m (fun n => (P n).polynomial F n) ↔ Single.Exact F P m) ∧
    (Sym.RigidSymmetric m (fun n => (P n).polynomial F n) ↔ Single.Border F P m) :=
  Single.symmetry (State.all_flats F) P m dp

theorem signed (m : Model) (v : P.Total)
    (dp : PolynomiallyBounded P.degree) (hp : PolynomiallyBounded P.count) :
    (P.Easy m ↔ P.Bounded m) ∧ (P.BorderEasy m ↔ P.Bounded m) :=
  Signed.classification_of_flats (State.all_flats F) m v dp hp

theorem symmetry (m : Model) (v : P.Total)
    (dp : PolynomiallyBounded P.degree) (hp : PolynomiallyBounded P.count) :
    (Sym.Symmetric m P.poly ↔ P.Easy m) ∧ (Sym.Symmetric m P.poly ↔ P.BorderEasy m) :=
  Signed.symmetric_ordinary (State.all_flats F) m v dp hp

theorem rigid_symmetry (m : Model) (v : P.Total)
    (dp : PolynomiallyBounded P.degree) (hp : PolynomiallyBounded P.count) :
    (Sym.RigidSymmetric m P.poly ↔ P.Easy m) ∧
    (Sym.RigidSymmetric m P.poly ↔ P.BorderEasy m) :=
  Signed.rigid_ordinary (State.all_flats F) m v dp hp

theorem signed_components (m : Model) (v : P.Total)
    (dp : PolynomiallyBounded P.degree) (hp : PolynomiallyBounded P.count) :
    P.ComponentsEasy m ↔ P.Bounded m :=
  Signed.component_classification P (State.all_flats F) m v dp hp

theorem no_VP (v : P.Total) (dp : PolynomiallyBounded P.degree)
    (hp : PolynomiallyBounded P.count) (wide : ¬P.Bounded .circuit) :
    ¬P.Easy .circuit ∧ ¬P.BorderEasy .circuit :=
  Signed.unbounded_treewidth (State.all_flats F) v dp hp wide

theorem signed_slack (m : Model) (hd : 0 < δ)
    (h : ∀ n i, (↑(max (P.G n i).l (P.G n i).r) : ℝ) ≤ (1-δ)*n)
    (dp : PolynomiallyBounded P.degree) (hp : PolynomiallyBounded P.count) :
    P.Classification m :=
  Signed.classification_slack (State.all_flats F).input (exclusion m) hd h dp hp

theorem longer_lists (m : Model) (v : P.Total) (hd : 0 < δ) (half : δ < 1/2)
    (hh : ∀ᶠ n : ℕ in atTop, (P.count n : ℝ) ≤ Real.exp ((n:ℝ)^(1/2-δ)))
    (dp : PolynomiallyBounded P.degree) (easy : P.BorderEasy m) : P.Bounded m :=
  Signed.subexponential_lower (State.all_flats F).input (exclusion m) v hd half hh dp easy

theorem unlimited_lists (m : Model) (hd : 0 < δ)
    (h : ∀ n i, (↑(max (P.G n i).l (P.G n i).r) : ℝ) ≤ (1-δ)*n)
    (dp : PolynomiallyBounded P.degree) (easy : P.BorderEasy m) : P.Bounded m :=
  Signed.unlimited_lower (State.all_flats F).input (exclusion m) hd h dp easy

/-- All five tests for any of the three stated hypotheses, applied
to the family as a whole. No bound on the orders of the patterns is
needed in the coefficient case. -/
theorem recognition (m : Model)
    (ok : P.Total ∨
      (∃ δ : ℝ, 0 < δ ∧ ∀ n i, (↑(max (P.G n i).l (P.G n i).r) : ℝ) ≤ (1-δ)*n) ∨
      ∀ n, NoCancellation (P.c n))
    (dp : PolynomiallyBounded P.degree) (hp : PolynomiallyBounded P.count) :
    (P.Easy m ↔ P.Bounded m) ∧
    (P.BorderEasy m ↔ P.Bounded m) ∧
    (P.ComponentsEasy m ↔ P.Bounded m) ∧
    (Sym.Symmetric m P.poly ↔ P.Bounded m) ∧
    (Sym.RigidSymmetric m P.poly ↔ P.Bounded m) :=
  Signed.recognition (State.all_flats F) m ok dp hp

theorem single_orbits (F : Type) [Field F] [CharZero F] (P : ℕ → Pattern) (m : Model)
    (dp : PolynomiallyBounded (fun n => (P n).deg)) :
    (Sym.Symmetric m (fun n => (P n).polynomial F n) ↔ Single.Exact F P m) ∧
    (Sym.Symmetric m (fun n => (P n).polynomial F n) ↔ Single.Border F P m) := by
  have e := Single.classification (State.all_flats F) m dp
  have o := Single.symmetric F P m
  exact ⟨o.trans e.1.symm,o.trans e.2.symm⟩

end TensorFrontier.Results
