import OAI.Hierarchy.GraphWirePorts

/-! # Degree assumptions for a witness -/
open OAI.Hierarchy
namespace TensorFrontier.State

structure Regular (G : IncidenceGraph) : Prop where
  edge : Nonempty G.E
  occupied : ∀ u, Nonempty (G.Incident u)
  degree : ∀ u, G.degree u ≤ 3

end TensorFrontier.State
