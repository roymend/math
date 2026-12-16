import TensorFrontier.SingleSieve

/-!
# A small rigid circuit for a single complete bipartite homomorphism sum

Enumerate all assignments on the shorter side. On the other side
the k choices are independent, so a single power suffices.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Rectangular.OnePattern

open TensorFrontier.Hom.Inj
open TensorFrontier.Hom.Inj.Parity (Row Matrix Letter Palette compatible Correct parity_game
  slide move_twice alphabet unpack zero_test translated impossible unitBit)
variable {k d n m : ℕ}

variable {X Y A B R F : Type} [Fintype A] [Fintype B] [CommSemiring R] [Field F]
  {l : Rearrange X Y → Equiv.Perm A} {r : Rearrange X Y → Equiv.Perm B}
  {Z : A → B → Poly F X Y} {N : ℕ}

theorem formula (k : ℕ) (U : A → B → R) :
    (complete k).hom U =
      ∑ x : Fin k → A, ∏ _j : Fin k, ∑ z : B, ∏ i : Fin k, U (x i) z := by
  rw [as_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun y _ => by rw [Fintype.prod_prod_type,prod_comm]

theorem swap (k : ℕ) (U : A → B → R) :
    (complete k).hom (Function.swap U) = (complete k).hom U := by
  rw [as_sum,as_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [Fintype.prod_prod_type,Fintype.prod_prod_type,prod_comm]

def expense (N : ℕ) := bundle (N+1) (bundle N (bundle N (bundle N 1)))

theorem assemble (h : Wired l r Z) (a : Fintype.card A ^ k ≤ N+1)
    (b : Fintype.card B ≤ N) (w : k ≤ N) :
    Built (trivialMotion X Y Unit) (expense N) (fun _ => (complete k).hom Z) := by
  let τ (p : Rearrange X Y) := Equiv.arrowCongr (Equiv.refl (Fin k)) (l p)
  let σ := pair (trivialMotion X Y Unit) τ
  let ρ := still (pair (still σ (Fin k)) r) (Fin k)
  have t := h.entry (ρ := ρ) (fun z => z.1.1.1.2 z.2) (fun z => z.1.2)
    (fun _ _ => rfl) (fun _ _ => rfl)
  have q : Fintype.card (Fin k) ≤ N := by simpa using w
  have g : Fintype.card (Fin k → A) ≤ N+1 := by rwa [Fintype.card_fun,Fintype.card_fin]
  exact ((((t.prod q).sum b).prod q).sum g).rewrite (fun _ => (formula k Z).symm)

theorem price : Moderate (fun N => expense N + expense N * expense N) := by
  have grow {u v} (a : Moderate u) (b : Moderate v) :
      Moderate (fun N => bundle (u N) (v N)) :=
    (a.add (Moderate.const 1)).mul (b.add (Moderate.const 1))
  have h := grow (Moderate.id.add (Moderate.const 1))
    (grow Moderate.id (grow Moderate.id (grow Moderate.id (Moderate.const 1))))
  exact h.add (h.mul h)

def polynomial (k n m : ℕ) (F : Type) [Field F] : Poly F (Fin n) (Fin m) :=
  (complete k).hom (fun a b => MvPolynomial.X (a,b))

theorem upper (F : Type) [Field F] (h : k ≤ min n m) (s : (min n m)^k ≤ n+m+1) :
    ∃ D : Circuit F (Fin n) (Fin m), D.val D.root = polynomial k n m F ∧ D.Rigid ∧
      D.size ≤ expense (n+m) + expense (n+m) * expense (n+m) := by
  let U (i : Fin n) (j : Fin m) : Poly F (Fin n) (Fin m) := MvPolynomial.X (i,j)
  have a : Wired Prod.fst Prod.snd U := Built.atom (fun z => .inr z) (fun _ _ => rfl)
  rcases le_total n m with e|e
  · rw [min_eq_left e] at s
    exact (assemble a (k := k) (by rwa [Fintype.card_fin])
      (by rw [Fintype.card_fin];omega) (by omega)).realize
  rw [min_eq_right e] at s
  have b := assemble a.exchange (N := n+m) (k := k) (by rwa [Fintype.card_fin])
    (by rw [Fintype.card_fin];omega) (by omega)
  exact (b.rewrite (Q := fun _ => polynomial k n m F) (fun _ => swap k U)).realize

end TensorFrontier.Hom.Rectangular.OnePattern
