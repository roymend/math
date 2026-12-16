/- Parts adapted from OpenAI, openai/math, revision 231fff3d84657fd4e36282e32c099d048bbe6b68.
Licensed under Apache-2.0. Modified for arbitrary coefficients with full wire support.
Original files in lean/OAI/Hierarchy/ named below. See THIRD_PARTY.md. -/
import OAI.Hierarchy.FixedGridCircuit
import OAI.Hierarchy.FixedPathFormula
import OAI.Hierarchy.TreeABPSeparation
import TensorFrontier.CutPrice
import TensorFrontier.PartitionPrice
import TensorFrontier.Tables
import TensorFrontier.Arithmetic

/-!
# Border lower bounds with arbitrary nonzero weights

The coefficient projections in CircuitSlotBorder, GraphWireFirstCut and
FormulaWirePartitions are applied directly to a general output. The
growth calculations adapt FixedGridCircuit, FixedGraphABP and
FixedPathFormula. The flat and copying inputs remain explicit.
-/

noncomputable section
open OAI OAI.Hierarchy OAI.LinearAlgebra.SpectralBooks
open SiteTensor Finset
open scoped Classical BigOperators NNReal
namespace TensorFrontier.State
open ABPFirstCut IncidenceGraph FormulaPartitionRank CircuitSlot Computability.VPVNP

def EuclideanInput (F : Type) [Field F] : Prop :=
  ∀ d : ℕ, 0 < d → ∃ P : HomogeneousFlat (AlgebraicClosure F) d, CopyLaw P.prices

def Hard (F : Type) [Field F] (m : Model) (G : IncidenceGraph) (k : ℕ) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ∀ p : MvPolynomial (G.TableVar n) F,
    FullOn univ (portTensor G p) → ¬ m.border (Fintype.card G.V) (n^k) p

variable {F : Type} [Field F]

theorem Hard.weighted {m : Model} {G : IncidenceGraph} {k : ℕ} (h : Hard F m G k) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ w : (G.E → Fin n) → F, (∀ a, w a ≠ 0) →
      ¬ m.border (Fintype.card G.V) (n^k) (tableSum G w) := by
  obtain ⟨N,hN⟩ := h
  exact ⟨N,fun n hn w hw => hN n hn _ (full_table G w hw)⟩

set_option maxHeartbeats 1000000 in
theorem circuit (eu : EuclideanInput F) (G : IncidenceGraph) [Nonempty G.E]
    (b k : ℕ) (hd : 2 ≤ Fintype.card G.V)
    (wide : ∀ U ∈ balancedFamily G.V, b ≤ (G.boundaryEdges U).card)
    (slope : ((k+1 : ℕ):ℝ)+1 < Real.sqrt b) :
    Hard F .circuit G k := by
  let d := Fintype.card G.V
  obtain ⟨P,copy⟩ := eu (Fintype.card G.E) Fintype.card_pos
  obtain ⟨N, hard⟩ := cut_lower (AlgebraicClosure F) G P copy (balancedFamily G.V)
    b (k+1) wide slope
  refine ⟨max N (4*(d+1)), ?_⟩
  intro n hn p ht host
  have pay : 4*(d+1) ≤ n := (le_max_right ..).trans hn
  have hn1 : 0<n := by omega
  have cl := closure_rankSumsOn_slotRead (F := AlgebraicClosure F)
    (τ := fun v : G.V => G.Incident v → Fin n) (ν := fun _ : G.E × Bool => Fin n)
    G.portOwner (G.portAssemble (q := n)) (fun U : balancedFamily G.V => U.val)
    (T := fun a => slotCoeff a Finset.univ
      (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) p))
    (s := balancedCircuitTerms d (n^k))
    (border_circuit_slot_sums (p := p) hd host)
  have lower := hard n ((le_max_left ..).trans hn) (balancedCircuitTerms d (n^k)) _ ht cl
  have upper : balancedCircuitTerms d (n^k) ≤ n^(k+1) := by
    calc
      _ ≤ (4*n^k)*(d+1) := Nat.mul_le_mul_right _ (by
        have := Nat.pow_pos hn1 (n:=k)
        omega)
      _ = n^k*(4*(d+1)) := by ring
      _ ≤ n^k*n := Nat.mul_le_mul_left _ pay
      _ = _ := (pow_succ n k).symm
  exact (Nat.not_lt_of_ge upper) lower

set_option maxHeartbeats 1000000 in
theorem branching (eu : EuclideanInput F) (G : IncidenceGraph) [Nonempty G.E]
    (b k : ℕ) (wide : ¬ G.CutwidthAtMost b) (slope : (k : ℝ) + 1 < Real.sqrt b) :
    Hard F .abp G k := by
  obtain ⟨P,copy⟩ := eu (Fintype.card G.E) Fintype.card_pos
  obtain ⟨N, hard⟩ := cut_lower (AlgebraicClosure F) G P copy (G.cutFamily b) b k
    (fun U hU => (G.mem_cutFamily.mp hU).le) slope
  refine ⟨N, ?_⟩
  intro n hn p ht host
  have form (I : Fintype (G.TableVar n)) :
      DegreeBorderAtMost (@HasABP (AlgebraicClosure F) (G.TableVar n) _ I)
        (Fintype.card G.V) (n^k) p := by
    rw [Subsingleton.elim I (G.tableVarFintype n)]
    exact host
  have cl := border_abp_first_cut_on_legs (ν := fun _ : G.E × Bool => Fin n)
    (τ := fun v : G.V => G.Incident v → Fin n) (f := p) (s := n^k)
    G.portOwner (G.portAssemble (q := n)) (G.cutFamily b) (G.empty_notMem_cutFamily b)
    (G.hitsEveryOrder_cutFamily wide) (form _)
  exact lt_irrefl _ (hard n hn (n^k) _ ht cl)

theorem tree (eu : EuclideanInput F) (k : ℕ) :
    ∃ h : ℕ, 1 ≤ h ∧ Hard F .abp (BinaryTree.graph h) k := by
  let b := (k+2)^2
  let h := 2*b+1
  let G := BinaryTree.graph h
  have : Nonempty G.E := ⟨BinaryTree.rootEdge (h := 2*b) false⟩
  have slope : (k : ℝ) + 1 < Real.sqrt b := by
    dsimp [b]
    push_cast
    rw [Real.sqrt_sq (show 0 ≤ (k : ℝ) + 2 by positivity)]
    linarith
  exact ⟨h,Nat.succ_pos _,branching eu G b k (BinaryTree.not_cutwidth_odd b) slope⟩

set_option maxHeartbeats 1000000 in
theorem path (eu : EuclideanInput F) (k : ℕ) :
    ∃ d, 2 ≤ d ∧ Hard F .formula (IncidenceGraph.path d) k := by
  obtain ⟨d, _, hd, grows⟩ := PathForcing.block_superpolynomial
    (C := 24 * Real.sqrt (2*Real.pi)) (by positivity)
    (fun d => (IncidenceGraph.path d).selectorError) k 2
  obtain ⟨N, grow⟩ := Filter.eventually_atTop.mp grows
  let G := IncidenceGraph.path d
  have : Nonempty G.E := ⟨⟨0, by omega⟩⟩
  obtain ⟨P,copy⟩ := eu (Fintype.card G.E) Fintype.card_pos
  refine ⟨d, hd, max N 2, ?_⟩
  intro n hn p ht host
  have hd' : 2 ≤ Fintype.card G.V := by simpa [G] using hd
  have cl := border_formula_partition_on_legs (V := G.V) (P := G.E × Bool) (F := F)
    (τ := fun v => G.Incident v → Fin n) (ν := fun _ => Fin n) (f := p) (s := n^k)
    G.portOwner (G.portAssemble (q := n)) hd' host
  have force := partition_lower (AlgebraicClosure F) G P copy (IncidenceGraph.path_connected d)
    hd' (s := n^k) ((le_max_right ..).trans hn) _ ht cl
  apply Nat.lt_irrefl (n ^ k)
  apply grow n ((le_max_left ..).trans hn) (n ^ k)
  simpa only [G, IncidenceGraph.blockCount, IncidenceGraph.path_order, PathForcing.blockCount,
    Nat.add_comm 1] using force

end TensorFrontier.State
