import TensorFrontier.Dynamic
import TensorFrontier.Dyadic
import TensorFrontier.Recover
import TensorFrontier.Transfer

/-!
# Polynomial overheads independent of the witness

In the lower bound we choose a power before the high-width graph.
Its arbitrary constants disappear into the threshold for n.
-/
noncomputable section
open Finset OAI OAI.Hierarchy OAI.Computability.VPVNP
open scoped Classical BigOperators
namespace TensorFrontier.Hom
open PolynomiallyBounded

variable {s d h : ℕ → ℕ} {k n q : ℕ} {m : Model}


theorem upper_poly (hp : PolynomiallyBounded h) (dp : PolynomiallyBounded d) (k : ℕ) :
    PolynomiallyBounded (fun n => sumCost n (h n) (d n) k) := by
  have t := ((const 4).mul PolynomiallyBounded.id).mul
    ((succ.pow (k+1)).mul (succ.mul (dp.add (const 1))))
  exact (const 2).add ((const 3).mul (hp.mul ((t.add (const 1)).add (const 1))))

def lowerCost (n s d : ℕ) :=
  Model.transferCost s d ((2*n+1)*(d+1)^4) (n*n^3)

theorem lower_poly (sp : PolynomiallyBounded s) (dp : PolynomiallyBounded d) :
    PolynomiallyBounded (fun n => lowerCost n (s n) (d n)) := by
  have i := PolynomiallyBounded.id
  have d1 := dp.add (const 1)
  have u := ((sp.add (const 2)).mul (((const 2).mul sp).add (const 3))).add
    (((const 2).mul (d1.pow 2)).mul sp)
  have r := (((i.mul (i.pow 3)).add (const 1)).pow 2).mul (const 4)
  have b := (u.mul ((r.add r).add (const 1))).add r
  have c := (((const 2).mul i).add (const 1)).mul (d1.pow 4)
  exact (const 2).add ((const 3).mul (c.mul ((d1.mul (b.add (const 1))).add (const 2))))

theorem variables_le (S : Net) (hq : 0 < q) :
    Fintype.card (S.G.TableVar q) ≤ Fintype.card S.V * q^3 := by
  calc
    _ = Nat.card (S.G.TableVar q) := Nat.card_eq_fintype_card.symm
    _ = ∑ v : S.V, q^S.G.degree v := by
      rw [IncidenceGraph.TableVar,Nat.card_sigma]
      apply sum_congr rfl
      intro v _
      rw [Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card]
      rfl
    _ ≤ ∑ _ : S.V, q^3 := sum_le_sum fun v _ => Nat.pow_le_pow_right hq (S.regular.degree v)
    _ = _ := by simp

variable {K T : Type} [Field K] [Fintype T] {G : T → Pattern} {c : T → K}
  {S : Net} {D z : ℕ}

theorem Recovers.transfer (recov : Recovers S G c n D q)
    (easy : m.through D z (source G c n)) (deg : (source G c n).totalDegree ≤ D)
    (v : Fintype.card S.V ≤ n) (w : S.target ≤ n) (hq : 0 < q) (qn : q ≤ n) :
    ∃ W : (S.E → Fin q) → K, (∀ b, W b ≠ 0) ∧
      m.border (Fintype.card S.V) (lowerCost n z D) (State.tableSum S.G W) := by
  obtain ⟨W,hw,red⟩ := recov.extract
  refine ⟨W,hw,(easy.transfer deg red _).mono ?_⟩
  have size := (variables_le S hq).trans (Nat.mul_le_mul v (Nat.pow_le_pow_left qn _))
  unfold lowerCost Model.transferCost Model.simBound
  gcongr

end TensorFrontier.Hom
