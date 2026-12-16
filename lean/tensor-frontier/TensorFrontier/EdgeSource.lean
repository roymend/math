import TensorFrontier.EdgeQuadratic
import TensorFrontier.ProjectionGame
import TensorFrontier.HeaderScale

/-!
# An ordinary list of binary-named edges of a projection game

The two finite label sets are allowed to have different sizes, both
bounded by a common constant. The word contains the number of edges,
then one projection and the two endpoint identifiers per edge. No
incidence matrix, vertex degree, port or assignment is supplied.
-/
noncomputable section
open scoped Classical
namespace TensorFrontier.Cubic.Parity.Projection.EdgeList

open Finset Hardness Hardness.Rows

abbrev Address (w : ℕ) := Fin w → Bool

structure Graph (n w : ℕ) (X Y : Type) where
  src : Fin n → Address w
  dst : Fin n → Address w
  map : Fin n → X → Y

variable {n w D k : ℕ} {X Y : Type} {M : Type}

def degree (f : Fin n → Address w) (a : Address w) :=
  (univ.filter fun i => f i = a).card

abbrev Header := Option (Option Bool)

def header (n : ℕ) : List Header :=
  List.replicate n none ++ (Tabulate.bits (n-1)).map (fun b => some (some b)) ++ [some none]

def degreeBound (G : Graph n w X Y) (D : ℕ) : Prop :=
  (∀ a, degree G.src a ≤ D) ∧ ∀ a, degree G.dst a ≤ D

def perfect (G : Graph n w X Y) :=
  ∃ (f : Address w → X) (g : Address w → Y),
    ∀ e, G.map e (f (G.src e)) = g (G.dst e)

def small (G : Graph n w X Y) :=
  ∀ (f : Address w → X) (g : Address w → Y),
    (∑ e, win (G.map e) (f (G.src e)) (g (G.dst e))) ≤ (n:ℝ)/250000

def promise (G : Graph n w X Y) (D : ℕ) (b : Bool) :=
  0 < n ∧ degreeBound G D ∧ (if b then perfect G else small G)

def cols (G : Graph n w X Y) : List (Col (Fin n)) :=
  (List.finRange w).map fun j e => (G.dst e j,G.src e j)

def encode (G : Graph n w X Y) (f : Fin n → M) :=
  Rule.word f (header n) (cols G) (List.finRange n)

abbrev Labels (k : ℕ) := Fin (k+1)
abbrev Tables (k : ℕ) := Σ a b : Fin (k+1), Labels a.val → Labels b.val
abbrev Letter (M : Type) := Header ⊕ Rows.Tag M

def problem (D k : ℕ) : Problem (Letter (Tables k)) := fun s b =>
  ∃ (n w : ℕ) (a c : Fin (k+1)) (G : Graph n w (Labels a.val) (Labels c.val)),
    s = encode G (fun e => (⟨a,c,G.map e⟩ : Tables k)) ∧ promise G D b

/-- The ordinary projection-game assertion in Cohen-Addad, Karthik and
Lee, SODA 2022, Theorem A.5 (full version, Theorem A.8), ε = 1/250000,
in the two-stack model with binary vertex names. -/
def Source := ∃ D k : ℕ, NPHard (problem D k)

def fixed (D k : ℕ) : Problem (Letter (Labels k → Labels k)) := fun s b =>
  ∃ (n w : ℕ) (G : Graph n w (Labels k) (Labels k)), s = encode G G.map ∧ promise G D b

end TensorFrontier.Cubic.Parity.Projection.EdgeList
