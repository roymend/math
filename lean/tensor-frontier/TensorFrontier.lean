import TensorFrontier.AbsoluteError
import TensorFrontier.CoverAccuracy
import TensorFrontier.DeletionArithmetic
import TensorFrontier.EdgeAccuracy
import TensorFrontier.ExpanderAnswers
import TensorFrontier.ExplicitClique
import TensorFrontier.FixedGap
import TensorFrontier.GraphLimits
import TensorFrontier.MatchingClique
import TensorFrontier.MatchingLower
import TensorFrontier.MatchingWidth
import TensorFrontier.OccurrenceGap
import TensorFrontier.OccurrenceWord
import TensorFrontier.OddPlane
import TensorFrontier.ParityHardness
import TensorFrontier.PlainCover
import TensorFrontier.ProjectionAccuracy
import TensorFrontier.ProjectionWord
import TensorFrontier.QuotientSum
import TensorFrontier.Recognition
import TensorFrontier.RectPresentations
import TensorFrontier.RectRepair
import TensorFrontier.RectSchedule
import TensorFrontier.RectSquareHom
import TensorFrontier.RectSubgraphs
import TensorFrontier.RobustClique
import TensorFrontier.RowCounterexample
import TensorFrontier.SaturatedClique
import TensorFrontier.Separation
import TensorFrontier.SingleImplications
import TensorFrontier.SingleRectangles
import TensorFrontier.SubgraphClassification
import TensorFrontier.SubgraphLogic
import TensorFrontier.SubgraphOrbits
import TensorFrontier.Tomar

/-!
# TensorFrontier

Main library. The proofs from the upstream spectral existence theorems
are separate so the assumptions can be inspected and the dependency
closures built independently. See Full.lean for the complete build.
-/
