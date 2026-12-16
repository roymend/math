import OAI.Hierarchy.PrimeFlats
import OAI.Hierarchy.Homogenization
import OAI.Hierarchy.FlatFieldTransfer
import OAI.Hierarchy.PaperBounds
import TensorFrontier.FlatInput

/-! # Homogeneous Euclidean placements from the upstream Lean proof -/
open OAI OAI.Hierarchy
namespace TensorFrontier.State

theorem flats (F : Type) [Field F] : AllHomogeneousFlats F :=
  allHomogeneousFlats_of_flats (fun d _ => prime_flats.all_dimensions _ d)

theorem all_flats (F : Type) [Field F] : Flats F :=
  fun d _ => prime_flats.all_dimensions _ d

end TensorFrontier.State
