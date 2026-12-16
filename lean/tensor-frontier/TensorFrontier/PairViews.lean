import TensorFrontier.QueryIndex
import TensorFrontier.OccurrenceMatrix

/-!
# The finite information needed from a pair of game edges

An edge pair carries two projection tables and, on each side, a
common-endpoint flag with the degree and port numbers when that
flag is set. All of this is original graph data.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity.Projection

variable {D n B : ℕ} {X Y : Type}

abbrev View (D : ℕ) (X Y : Type) :=
  Bool × (X → Y) × (X → Y) × Bounded.Mark D × Bounded.Mark D

def Endpoints.pairInfo (S : Endpoints D n) :
    (Σ i, Bounded.Rank (S.degree i)) → (Σ i, Bounded.Rank (S.degree i)) → Bounded.Mark D
  | ⟨x,i⟩,⟨y,j⟩ => if eq : y = x then some ⟨S.degree x,i,eq ▸ j⟩ else none

def Game.view (G : Game D n X Y) (e f : Fin n) : View D X Y :=
  (decide (e = f), G.map e, G.map f, G.dst.pairInfo (G.dst.slots e) (G.dst.slots f),
    G.src.pairInfo (G.src.slots e) (G.src.slots f))

def widenMark {T A : Type} [Fintype T] [Nonempty T]
    (h : D * Fintype.card T ≤ B) (x y : A × T) : Bounded.Mark D → Bounded.Mark B
  | none => none
  | some ⟨d,i,j⟩ => if y.1 = x.1 then
      some ⟨countDegree h d,localIndex h d (i,x.2),localIndex h d (j,y.2)⟩ else none

variable [Fintype X] [Fintype Y]

def liftView (v : View D X Y) :
    Query X Y → Query X Y → Bounded.Mark (bound D X Y)
  | .inl x,.inl y => widenMark leftBound x y v.2.2.2.1
  | .inr x,.inr y => widenMark rightBound x y v.2.2.2.2
  | _,_ => none

def compareQueries (v : View D X Y) (x y : Coins X Y) (i j : Four) :=
  liftView v (locateQuery v.2.1 x i) (locateQuery v.2.2.1 y j)

end TensorFrontier.Cubic.Parity.Projection
