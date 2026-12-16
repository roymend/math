import TensorFrontier.Preserve
import TensorFrontier.FlatInput

/-!
# Uniform lower bounds for clique with arbitrary full-support weights

The threshold is independent of the actual weights. The conclusion
concerns the Zariski closure of a single degree component, even if the
approximating programs compute polynomials of arbitrarily high degree.
-/
noncomputable section
open Finset MvPolynomial OAI OAI.Hierarchy OAI.Computability.VPVNP
open scoped Classical BigOperators
namespace TensorFrontier.Clique
variable {F : Type} [Field F] {n k d q : ℕ}
  {S T : Finset (Fin n)} {i j : Fin n}
variable {a b s : ℕ} {m : Model} {G : IncidenceGraph}

def Lower (F : Type) [Field F] (m : Model) (k b : ℕ) :=
  ∃ N, ∀ n ≥ N, ∀ w : Finset (Fin n) → F, (∀ S, S.card = k → w S ≠ 0) →
    ¬m.border (deg k) (n^b) (weighted k w)

theorem Lower.border (h : Lower F m k b) :
    ∃ N, ∀ n ≥ N, ¬m.border (deg k) (n^b) (poly F n k) := by
  obtain ⟨N,hN⟩ := h
  exact ⟨N,fun n hn => hN n hn _ (fun _ _ => one_ne_zero)⟩

theorem Lower.exact (h : Lower F m k b) :
    ∃ N, ∀ n ≥ N, ¬m.computes (n^b) (poly F n k) := by
  obtain ⟨N,hN⟩ := h.border
  exact ⟨N,fun n hn e => hN n hn (e.border _)⟩

theorem labels (G : IncidenceGraph) (hd : ∀ v, G.degree v ≤ a)
    (h : Fintype.card G.V ≤ q) (hq : 0 < q) (l : q^(a+1) ≤ n) :
    Nonempty (G.TableVar q ↪ Fin n) := by
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_fin]
  calc
    _ = Nat.card (G.TableVar q) := Nat.card_eq_fintype_card.symm
    _ = ∑ v : G.V, q^G.degree v := by
      rw [IncidenceGraph.TableVar,Nat.card_sigma]
      apply sum_congr rfl
      intro v _
      rw [Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card]
      rfl
    _ ≤ ∑ _ : G.V, q^a := sum_le_sum fun v _ => Nat.pow_le_pow_right hq (hd v)
    _ = Fintype.card G.V*q^a := by simp
    _ ≤ q*q^a := Nat.mul_le_mul_right _ h
    _ ≤ n := by rwa [← pow_succ']

theorem pay (b d : ℕ) (h : 15+2*(d+1)^2 ≤ n) :
    Model.singleCost (n^b) d ≤ n^(2*b+1) := by
  let x := n^b
  have one : 1 ≤ x := Nat.one_le_pow b n (by omega)
  have vv : x ≤ x*x := by nlinarith
  rw [pow_succ',mul_comm 2 b,pow_mul,pow_two]
  calc
    _ ≤ 3*x*(5*x) + 2*(d+1)^2*(x*x) :=
      Nat.add_le_add (Nat.mul_le_mul (by change x+2 ≤ _; omega)
        (by change 2*x+3 ≤ _; omega)) (Nat.mul_le_mul_left _ vv)
    _ = (15+2*(d+1)^2)*(x*x) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ h

theorem lower_of_graph (hd : ∀ v, G.degree v ≤ a)
    (hard : State.Hard F m G ((a+2)*(2*b+1))) : Lower F m (Fintype.card G.V) b := by
  let k := Fintype.card G.V
  obtain ⟨C,hC⟩ := hard.weighted
  obtain ⟨N,hN⟩ := Hom.dyadic (a+1) (C+k+1) (Nat.succ_pos _)
  refine ⟨N+15+2*(deg k+1)^2,?_⟩
  intro n hn w hw small
  obtain ⟨p,big,lo,hi⟩ := hN n (by omega)
  obtain ⟨f⟩ := labels G hd (by change k ≤ _; omega) (by positivity) lo
  apply hC (2^p) (by omega) (w ∘ display f) (fun z => hw _ (display_size f z))
  apply (reduce f small le_rfl).mono
  rw [pow_mul]
  exact (pay b (deg k) (by omega)).trans (Nat.pow_le_pow_left hi _)

theorem slopes (flats : Flats F) (m : Model) (b : ℕ) : ∃ k, Lower F m k b := by
  obtain ⟨G,family,hard⟩ := State.witnesses flats.input m (5*(2*b+1))
  exact ⟨_,lower_of_graph family.regular.degree hard⟩

end TensorFrontier.Clique
