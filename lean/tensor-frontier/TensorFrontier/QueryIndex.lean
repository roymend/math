import TensorFrontier.QueryDegrees

/-!
# The incidence bijection for all parity equations
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity.Projection

variable {D n : ℕ} {X Y : Type} [Fintype X] [Fintype Y]

def bound (D : ℕ) (X Y : Type) [Fintype X] [Fintype Y] :=
  D * Fintype.card (LeftTag X Y) + D * Fintype.card (RightTag X Y)

theorem leftBound : D * Fintype.card (LeftTag X Y) ≤ bound D X Y := Nat.le_add_right _ _
theorem rightBound : D * Fintype.card (RightTag X Y) ≤ bound D X Y := Nat.le_add_left _ _

abbrev amount (X Y : Type) [Fintype X] [Fintype Y] := Fintype.card (Coins X Y)

def unfoldIndex (n : ℕ) (X Y : Type) [Fintype X] [Fintype Y] :
    Fin (n * amount X Y) ≃ Fin n × Coins X Y :=
  finProdFinEquiv.symm.trans (prodCongr (Equiv.refl _) (Fintype.equivFin _).symm)

namespace Game
variable (G : Game D n X Y)

abbrev Variables := (Fin G.dst.count × Cube Y) ⊕ (Fin G.src.count × Cube X)

def times : G.Variables → Fin (bound D X Y)
  | .inl (y,_) => countDegree leftBound (G.dst.degree y)
  | .inr (x,_) => countDegree rightBound (G.src.degree x)

def each : (Fin n × Coins X Y × Four) ≃ Fin n × Query X Y where
  toFun q := (q.1, occurrences (G.map q.1) q.2)
  invFun q := (q.1, (occurrences (G.map q.1)).symm q.2)
  left_inv := by intro q; simp
  right_inv := by intro q; simp

def assemble : (Fin n × Query X Y) ≃ (Σ v, Bounded.Rank (G.times v)) :=
  (prodSumDistrib _ _ _).trans <|
    (sumCongr (indexAt leftBound G.dst (Cube Y))
      (indexAt rightBound G.src (Cube X))).trans <|
    (sumSigmaDistrib (fun v => Bounded.Rank (G.times v))).symm

def equations : Bounded (bound D X Y) (n * amount X Y) where
  Key := G.Variables
  degree := G.times
  pos := (prodCongr (unfoldIndex n X Y) (Equiv.refl Four)).trans <|
    (prodAssoc _ _ _).trans <| G.each.trans G.assemble

theorem at_position (e : Fin n) (q : Coins X Y) (i : Four) :
    G.equations.pos ((unfoldIndex n X Y).symm (e,q),i) =
      G.assemble (e,locateQuery (G.map e) q i) := by
  let U := unfoldIndex n X Y
  change G.assemble (G.each ((U (U.symm (e,q))).1,(U (U.symm (e,q))).2,i)) =
    G.assemble (e,locateQuery (G.map e) q i)
  rw [apply_symm_apply]
  rfl

end Game

end TensorFrontier.Cubic.Parity.Projection
