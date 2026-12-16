import TensorFrontier.Tiny

/-! # Quadratic substitutions in formulas and circuits -/
noncomputable section
open OAI OAI.Hierarchy OAI.Computability.VPVNP
open Finset MvPolynomial
open scoped Classical BigOperators
namespace TensorFrontier
namespace Build
variable {F σ τ : Type} [Field F] [Fintype τ]
  (y : σ → MvPolynomial τ F) (hy : ∀ i, (y i).totalDegree ≤ 2)
include hy

def work (τ : Type) [Fintype τ] := labelCost τ + labelCost τ + 1

def simCost (τ : Type) [Fintype τ] (s : ℕ) := s * work τ + labelCost τ

omit hy in
theorem simCost_mono {s t : ℕ} (h : s ≤ t) : simCost τ s ≤ simCost τ t :=
  Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _

theorem tree_sub (f : Formula F σ) :
    Build .formula ∅ (simCost τ f.cost) (aeval y f.polynomial) := by
  induction f with
  | constant c =>
    simp only [Formula.polynomial,LinearAlgebra.SpectralBooks.expressionPolynomial,aeval_C]
    exact (constant c).relax ((label_pos _).trans (Nat.le_add_left ..))
  | input i =>
    simp only [Formula.polynomial,LinearAlgebra.SpectralBooks.expressionPolynomial,aeval_X]
    exact (small (hy i)).relax (Nat.le_add_left ..)
  | add f g hf hg =>
    rw [show Formula.polynomial (.add f g) = Formula.polynomial f + Formula.polynomial g from rfl,map_add]
    exact (hf.add hg).relax (by
      simp only [MatrixMultiplication.Arithmetic.Expression.cost,simCost,Nat.add_mul,Nat.one_mul]
      unfold work; omega)
  | sub f g hf hg =>
    rw [show Formula.polynomial (.sub f g) = Formula.polynomial f - Formula.polynomial g from rfl,map_sub]
    exact (hf.sub hg).relax (by
      simp only [MatrixMultiplication.Arithmetic.Expression.cost,simCost,Nat.add_mul,Nat.one_mul]
      unfold work; omega)
  | mul f g hf hg =>
    rw [show Formula.polynomial (.mul f g) = Formula.polynomial f * Formula.polynomial g from rfl,map_mul]
    exact (mul (by decide) hf hg).relax (by
      simp only [MatrixMultiplication.Arithmetic.Expression.cost,simCost,Nat.add_mul,Nat.one_mul]
      unfold work; omega)

def bank {n : ℕ} (g : Program F σ n) := Set.range (fun i => aeval y (g.run C X i))

theorem read_sub {n : ℕ} (g : Program F σ n) (a : Ref F σ n) :
    Build .circuit (bank y g) (labelCost τ) (aeval y (a.read C X (g.run C X))) := by
  cases a with
  | var i => rw [Ref.read,aeval_X]; exact small (hy i)
  | const c => rw [Ref.read,aeval_C]; exact (constant _).relax (label_pos _)
  | gate i => exact (given (show _ ∈ bank y g from ⟨i,rfl⟩)).relax (Nat.zero_le _)

theorem program_sub {n t : ℕ} (g : Program F σ n) {p : MvPolynomial τ F}
    (h : Build .circuit (bank y g) t p) :
    Build .circuit ∅ (n * work τ + t) p := by
  induction g generalizing t with
  | nil =>
    have e : bank y (Program.nil : Program F σ 0) = ∅ := by simp [bank]
    simpa [e] using h
  | @snoc n g op a b ih =>
    let z := aeval y (op.apply (a.read C X (g.run C X)) (b.read C X (g.run C X)))
    have f : Build .circuit (bank y g) (work τ) z := by
      have ha := read_sub y hy g a
      have hb := read_sub y hy g b
      unfold z
      cases op with
      | add => rw [BinOp.apply,map_add]; exact ha.add hb
      | sub => rw [BinOp.apply,map_sub]; exact ha.sub hb
      | mul => rw [BinOp.apply,map_mul]; exact mul (by decide) ha hb
    have sub : bank y (g.snoc op a b) ⊆ insert z (bank y g) := by
      rintro _ ⟨i,rfl⟩
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [Program.run,Fin.lastCases_last] using Set.mem_insert z (bank y g)
      · simp only [Program.run,Fin.lastCases_castSucc]
        exact Set.mem_insert_of_mem _ (show _ ∈ bank y g from ⟨j,rfl⟩)
    rw [Nat.succ_mul,add_assoc]
    exact ih (share (by decide) f (h.mono sub))

theorem circuit_sub {n : ℕ} (c : Circuit F σ n) :
    Build .circuit ∅ (simCost τ n) (aeval y c.polynomial) :=
  program_sub y hy c.program (read_sub y hy c.program c.output)

end Build
end TensorFrontier
