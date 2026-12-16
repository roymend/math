import TensorFrontier.WirePlacement

/-!
# Summing the common coordinates of a bundle of wires

Each ordered pair of atoms contributes c wires, including both orders
and loops. Reindex the ends by the incident atom, the other atom, the
copy and the orientation. Each atom is incident with 2c|A| ends.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Robust

namespace Placement
variable {A D H : Type} [Fintype A] [Fintype D] [DecidableEq D]
  {c : ℕ} {a : ℝ}

abbrev Edges (A : Type) (c : ℕ) := A × A × Fin c
abbrev Ends (A : Type) (c : ℕ) := Edges A c × Bool

def facing : Ends A c ≃ A × A × Fin c × Bool where
  toFun i := if i.2 then (i.1.2.1,i.1.1,i.1.2.2,i.2) else (i.1.1,i.1.2.1,i.1.2.2,i.2)
  invFun i := if i.2.2.2 then ((i.2.1,i.1,i.2.2.1),true) else ((i.1,i.2.1,i.2.2.1),false)
  left_inv := by rintro ⟨⟨x,y,z⟩,b⟩;cases b <;> rfl
  right_inv := by rintro ⟨x,y,z,b⟩;cases b <;> rfl

abbrev tail (i : Ends A c) := (facing i).1

variable [DecidableEq A]

def sites (h : 2*a^2 < 1) (b : A → D) (c : ℕ) :
    Ends A c ↪ Space (dim D (Edges A c)) := embed h (fun e => b e.1) (fun e => b e.2.1)

theorem norm_sites (h : 2*a^2 < 1) (b : A → D) (i : Ends A c) : ‖sites h b c i‖ = 1 :=
  embed_norm h _ _ _

theorem opp_sites (h : 2*a^2 < 1) (b : A → D) (e : Edges A c) :
    sites h b c (e,true) = -sites h b c (e,false) := rfl

def bit {X : Type} [DecidableEq X] (x y : X) : ℝ := if x = y then 1 else 0

theorem coord (h : 2*a^2 < 1) (b : A → D) (u : D) (i : Ends A c) :
    block (Edges A c) u (sites h b c i) =
    a * (bit u (b (tail i)) - bit u (b (facing i).2.1)) := by
  obtain ⟨⟨x,y,z⟩,d⟩ := i
  cases d <;> simp [sites,embed,ends,tail,facing,component,bit]
  ring

def countAt {X : Type} [DecidableEq X] (b : A → X) (u : X) := #{x | b x = u}

omit [DecidableEq A] in
theorem bit_sum {X : Type} [DecidableEq X] (b : A → X) (u : X) :
    ∑ x, bit u (b x) = (countAt b u:ℝ) := by
  simp [bit,countAt,eq_comm]

omit [DecidableEq A] [Fintype D] in
theorem two_atoms (b : A → D) (u : D) (χ : D → Fin 3) (j : Fin 3) :
    ∑ x, ∑ y, bit j (χ (b x)) * (bit u (b x) - bit u (b y)) =
    countAt b u * ((Fintype.card A:ℝ) * bit j (χ u) - countAt (χ ∘ b) j) := by
  have fixed (x : A) : bit j (χ (b x)) * bit u (b x) = bit j (χ u) * bit u (b x) := by
    by_cases e : u = b x
    · rw [e]
    simp [bit,e]
  simp only [mul_sub,fixed,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
    ← mul_sum,← sum_mul,bit_sum]
  unfold Function.comp
  ring

theorem balance (h : 2*a^2 < 1) (b : A → D) (u : D) (χ : D → Fin 3) (j : Fin 3) :
    block (Edges A c) u (gather (fun i => χ (b (tail i))) (sites h b c) j) =
    2*c*a * countAt b u * ((Fintype.card A:ℝ)*bit j (χ u) - countAt (χ ∘ b) j) := by
  rw [gather,map_sum,sum_filter]
  have e : ∀ i : Ends A c, (if χ (b (tail i)) = j then block (Edges A c) u
      (sites h b c i) else 0) = a*(bit j (χ (b (tail i))) *
      (bit u (b (tail i)) - bit u (b (facing i).2.1))) := by
    intro i
    rw [coord]
    by_cases he : χ (b (tail i)) = j
    · simp [bit,he]
    simp [bit,he,Ne.symm he]
  simp_rw [e]
  have reindex := (facing (A := A) (c := c)).sum_comp
    (fun i => a*(bit j (χ (b i.1)) * (bit u (b i.1) - bit u (b i.2.1))))
  refine reindex.trans ?_
  simp only [Fintype.sum_prod_type,sum_const,card_univ,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_fin,nsmul_eq_mul]
  rw [← sum_congr rfl (fun x _ => mul_sum _ _ _),← sum_congr rfl (fun x _ => congrArg
    (fun y : ℝ => ((↑(c*2):ℝ) * y)) (mul_sum _ _ _)),← mul_sum,← mul_sum,two_atoms]
  push_cast
  ring

end Placement

end TensorFrontier.Robust
