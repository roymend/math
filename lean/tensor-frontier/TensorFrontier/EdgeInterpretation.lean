import TensorFrontier.EdgePorts

/-!
# Interpreting an edge list as a finite game
-/
noncomputable section
open scoped Classical
namespace TensorFrontier.Cubic.Parity.Projection.EdgeList

open Finset Hardness Hardness.Rows

open Ports

variable {n w D : ℕ} {X Y : Type} (G : Graph n w X Y) (h : degreeBound G D)

def game : Game D n X Y where
  src := ends G.src h.1
  dst := ends G.dst h.2
  map := G.map

theorem yes (hg : perfect G) : (game G h).perfect := by
  obtain ⟨f,g,hg⟩ := hg
  refine ⟨f ∘ name G.src,g ∘ name G.dst,fun i => ?_⟩
  change G.map i (f (name G.src (vertex G.src i))) = g (name G.dst (vertex G.dst i))
  rw [name_vertex,name_vertex,hg]

def everywhere [Nonempty X] (f : Fin n → Address w) (u : Fin (count f) → X) (a : Address w) :=
  if v : a ∈ Set.range f then u (labels f ⟨a,v⟩) else Classical.arbitrary X

theorem everywhere_at [Nonempty X] (f : Fin n → Address w) (u : Fin (count f) → X) (i : Fin n) :
    everywhere f u (f i) = u (vertex f i) := by
  simp [everywhere,vertex]

theorem no [Nonempty X] [Nonempty Y] (hg : small G) : (game G h).small := by
  intro f g
  let f' : Fin (count G.src) → X := f
  let g' : Fin (count G.dst) → Y := g
  refine le_of_eq_of_le ?_ (hg (everywhere G.src f') (everywhere G.dst g'))
  refine sum_congr rfl fun i _ => ?_
  rw [everywhere_at, everywhere_at]
  rfl

theorem correct [Nonempty X] [Nonempty Y] (b : Bool)
    (hg : if b then perfect G else small G) :
    if b then (game G h).perfect else (game G h).small := by
  cases b
  · exact no G h hg
  · exact yes G h hg

end TensorFrontier.Cubic.Parity.Projection.EdgeList
