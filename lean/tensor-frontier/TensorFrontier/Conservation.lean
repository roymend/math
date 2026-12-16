import TensorFrontier.Parity
import TensorFrontier.WireChanges

/-!
# Conservation of labels, including extra cycles and repeated edges

Every interior vertex contributes an even multiple of a single group
element. The two marked ends of each wire give the entire remainder.
-/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom

open Net
namespace Kit
variable (D : Kit)

variable {P : Pattern} (x : P.V → D.Base) (a : D.S.Act P)

variable (h : Flow (D.roles x) a)
include h

theorem conservation (e : D.S.E) :
    D.delta (D.hist x a) e =
      D.portValues x a h (e,false) + D.portValues x a h (e,true) := by
  rw [D.delta_flags]
  exact Net.Flow.flag_sum (fun v => D.showAt e (x v)) (D.roles x) a h D.xor e

end Kit
end TensorFrontier.Hom
