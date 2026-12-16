import TensorFrontier.ActualDegree
import TensorFrontier.AllPolygon
import TensorFrontier.Boxes
import TensorFrontier.ColorFeed
import TensorFrontier.CutDensity
import TensorFrontier.DoubleCut
import TensorFrontier.EdgeBridge
import TensorFrontier.ExpanderAnswers
import TensorFrontier.ForceTriangle
import TensorFrontier.GateSupports
import TensorFrontier.InnerMetric
import TensorFrontier.Isolation
import TensorFrontier.MatchingClique
import TensorFrontier.MatchingWidth
import TensorFrontier.Numbering
import TensorFrontier.OccurrenceWord
import TensorFrontier.OddGrowth
import TensorFrontier.PlainCover
import TensorFrontier.PlugCut
import TensorFrontier.PlugGirth
import TensorFrontier.PortEncoding
import TensorFrontier.PowerLimit
import TensorFrontier.ProjectionWord
import TensorFrontier.QuotientSum
import TensorFrontier.RectSchedule
import TensorFrontier.RectSquareHom
import TensorFrontier.RectSubgraphs
import TensorFrontier.Reroute
import TensorFrontier.RowCost
import TensorFrontier.SaturatedClique
import TensorFrontier.SingleRectangles
import TensorFrontier.SmallSide
import TensorFrontier.SubgraphLogic
import TensorFrontier.SymmetricProducts
import TensorFrontier.Vertical

/-! # Results using only Lean, Mathlib and the packages pinned by Mathlib -/

#print axioms TensorFrontier.Angles.Cone.cat
#print axioms TensorFrontier.Angles.realize
#print axioms TensorFrontier.Angles.short_span
#print axioms TensorFrontier.ArrayTensor.power_add_rank
#print axioms TensorFrontier.ArrayTensor.tendsto_log_rank
#print axioms TensorFrontier.ArrayTensor.tendsto_rank_root
#print axioms TensorFrontier.ComparisonSpace.cat0
#print axioms TensorFrontier.Counting.BijectiveGame.indist
#print axioms TensorFrontier.Counting.Interp.quadratic
#print axioms TensorFrontier.Counting.Interp.rigid
#print axioms TensorFrontier.Counting.Interp.wire_count
#print axioms TensorFrontier.Counting.Network.orbit_size
#print axioms TensorFrontier.Counting.Network.rigid_of_distinct
#print axioms TensorFrontier.Counting.Play.Replies.injections
#print axioms TensorFrontier.Counting.counterexample
#print axioms TensorFrontier.Counting.eval_formal
#print axioms TensorFrontier.Counting.formal_empty
#print axioms TensorFrontier.Counting.interpolate_half
#print axioms TensorFrontier.Counting.multiplicity
#print axioms TensorFrontier.Counting.normal_half
#print axioms TensorFrontier.Counting.not_conjecture_7_7
#print axioms TensorFrontier.Cubic.Girth.Branch.budget
#print axioms TensorFrontier.Cubic.Girth.Large.egirth
#print axioms TensorFrontier.Cubic.Girth.Plug.Rising.spread
#print axioms TensorFrontier.Cubic.Girth.Plug.route
#print axioms TensorFrontier.Cubic.Girth.Plug.via_matching
#print axioms TensorFrontier.Cubic.Girth.Words.rising
#print axioms TensorFrontier.Cubic.Girth.Words.simple
#print axioms TensorFrontier.Cubic.Girth.cat_eq
#print axioms TensorFrontier.Cubic.Girth.cut_eq
#print axioms TensorFrontier.Cubic.Girth.high
#print axioms TensorFrontier.Cubic.Girth.lifted
#print axioms TensorFrontier.Cubic.Girth.one_query
#print axioms TensorFrontier.Cubic.Girth.ptolemy_eq
#print axioms TensorFrontier.Cubic.Girth.upper
#print axioms TensorFrontier.Cubic.Hardness.Machine.eval_pipe
#print axioms TensorFrontier.Cubic.Hardness.Machine.eval_rename
#print axioms TensorFrontier.Cubic.Hardness.Machine.run_rename
#print axioms TensorFrontier.Cubic.Hardness.NPHard.map
#print axioms TensorFrontier.Cubic.Hardness.NPHard.post
#print axioms TensorFrontier.Cubic.Hardness.Poly.rename
#print axioms TensorFrontier.Cubic.Hardness.Rows.Rule.quadratic
#print axioms TensorFrontier.Cubic.Hardness.Scheme.translate
#print axioms TensorFrontier.Cubic.Hardness.Sweeper.eval
#print axioms TensorFrontier.Cubic.Hardness.Tabulate.linear
#print axioms TensorFrontier.Cubic.Hardness.Tabulate.product
#print axioms TensorFrontier.Cubic.Hardness.block_inj
#print axioms TensorFrontier.Cubic.Hardness.count_size
#print axioms TensorFrontier.Cubic.Hardness.low_pos
#print axioms TensorFrontier.Cubic.Hardness.matching
#print axioms TensorFrontier.Cubic.Hardness.matrix_inj
#print axioms TensorFrontier.Cubic.Hardness.recover
#print axioms TensorFrontier.Cubic.Network.cat_eq
#print axioms TensorFrontier.Cubic.Network.cut_eq
#print axioms TensorFrontier.Cubic.Network.dense
#print axioms TensorFrontier.Cubic.Network.ptolemy_eq
#print axioms TensorFrontier.Cubic.Network.simple
#print axioms TensorFrontier.Cubic.Network.three
#print axioms TensorFrontier.Cubic.Network.triangle_free
#print axioms TensorFrontier.Cubic.Parity.Amp.Rim.matching
#print axioms TensorFrontier.Cubic.Parity.Amp.amplifier
#print axioms TensorFrontier.Cubic.Parity.Amp.ratio
#print axioms TensorFrontier.Cubic.Parity.Bounded.compile
#print axioms TensorFrontier.Cubic.Parity.Bounded.lower
#print axioms TensorFrontier.Cubic.Parity.Bounded.sound
#print axioms TensorFrontier.Cubic.Parity.Bounded.sum_scores
#print axioms TensorFrontier.Cubic.Parity.Form.card_points
#print axioms TensorFrontier.Cubic.Parity.Form.maximum
#print axioms TensorFrontier.Cubic.Parity.Form.translated
#print axioms TensorFrontier.Cubic.Parity.Projection.EdgeList.Ports.bijective
#print axioms TensorFrontier.Cubic.Parity.Projection.EdgeList.Source
#print axioms TensorFrontier.Cubic.Parity.Projection.EdgeList.Source.bounded
#print axioms TensorFrontier.Cubic.Parity.Projection.EdgeList.annotation_time
#print axioms TensorFrontier.Cubic.Parity.Projection.EdgeList.correct
#print axioms TensorFrontier.Cubic.Parity.Projection.EdgeList.correct_view
#print axioms TensorFrontier.Cubic.Parity.Projection.EdgeList.disjoint
#print axioms TensorFrontier.Cubic.Parity.Projection.EdgeList.fixed_hard
#print axioms TensorFrontier.Cubic.Parity.Projection.EdgeList.problem
#print axioms TensorFrontier.Cubic.Parity.Projection.EdgeList.table_time
#print axioms TensorFrontier.Cubic.Parity.Projection.Game.completeness
#print axioms TensorFrontier.Cubic.Parity.Projection.Game.expand_time
#print axioms TensorFrontier.Cubic.Parity.Projection.Game.incompatible
#print axioms TensorFrontier.Cubic.Parity.Projection.Game.perfect_fraction
#print axioms TensorFrontier.Cubic.Parity.Projection.Game.recover_view
#print axioms TensorFrontier.Cubic.Parity.Projection.Game.small_fraction
#print axioms TensorFrontier.Cubic.Parity.Projection.Game.soundness
#print axioms TensorFrontier.Cubic.Parity.Projection.Game.translate
#print axioms TensorFrontier.Cubic.Parity.Projection.bias
#print axioms TensorFrontier.Cubic.Parity.Projection.cover_unique
#print axioms TensorFrontier.Cubic.Parity.Projection.inversion
#print axioms TensorFrontier.Cubic.Parity.Projection.parseval
#print axioms TensorFrontier.Cubic.Parity.Projection.precompute
#print axioms TensorFrontier.Cubic.Parity.Projection.pure_labels
#print axioms TensorFrontier.Cubic.Parity.Projection.query_bound
#print axioms TensorFrontier.Cubic.Parity.Projection.query_complete
#print axioms TensorFrontier.Cubic.Parity.Wheel.rounding
#print axioms TensorFrontier.Cubic.Parity.test_maximum
#print axioms TensorFrontier.Cubic.Parity.twelve
#print axioms TensorFrontier.Cubic.Subcubic.cut_formula
#print axioms TensorFrontier.Cubic.Subcubic.regularization
#print axioms TensorFrontier.Cubic.Subcubic.total_lower
#print axioms TensorFrontier.Cubic.Subcubic.total_upper
#print axioms TensorFrontier.Cubic.Valid.four
#print axioms TensorFrontier.Cubic.Valid.half_budget
#print axioms TensorFrontier.Cubic.Valid.rounding
#print axioms TensorFrontier.Expanders.Curve.family
#print axioms TensorFrontier.Expanders.Curve.fibers
#print axioms TensorFrontier.Expanders.Curve.walk
#print axioms TensorFrontier.Expanders.bounds
#print axioms TensorFrontier.Expanders.clique_quadratic
#print axioms TensorFrontier.Expanders.cone_lower
#print axioms TensorFrontier.Expanders.counterexample
#print axioms TensorFrontier.Expanders.expansion.sdp_bound
#print axioms TensorFrontier.Expanders.gap
#print axioms TensorFrontier.Expanders.no_constant
#print axioms TensorFrontier.Expanders.walkIdentity.connected
#print axioms TensorFrontier.Expanders.walkIdentity.expand
#print axioms TensorFrontier.Hom.Inj.Cover.branches
#print axioms TensorFrontier.Hom.Inj.Cover.pins
#print axioms TensorFrontier.Hom.Inj.Cover.place_grid
#print axioms TensorFrontier.Hom.Inj.Cover.width
#print axioms TensorFrontier.Hom.Inj.Family.logic
#print axioms TensorFrontier.Hom.Inj.Merge.expansion
#print axioms TensorFrontier.Hom.Inj.Merge.sieve
#print axioms TensorFrontier.Hom.Inj.Parity.parity_game
#print axioms TensorFrontier.Hom.Inj.Parity.separates
#print axioms TensorFrontier.Hom.Inj.Parity.twin
#print axioms TensorFrontier.Hom.Inj.Saturated.Series.logic
#print axioms TensorFrontier.Hom.Inj.Saturated.clique_projection
#print axioms TensorFrontier.Hom.Inj.Saturated.counting_forces_deletion
#print axioms TensorFrontier.Hom.Inj.Saturated.layout_or_thin
#print axioms TensorFrontier.Hom.Inj.Saturated.thin_iff
#print axioms TensorFrontier.Hom.Inj.Saturated.thin_logic
#print axioms TensorFrontier.Hom.Inj.clone_transfer
#print axioms TensorFrontier.Hom.Inj.color_select
#print axioms TensorFrontier.Hom.Inj.count_lifts
#print axioms TensorFrontier.Hom.Inj.counting_lower
#print axioms TensorFrontier.Hom.Inj.filter_project
#print axioms TensorFrontier.Hom.Inj.mass_pos
#print axioms TensorFrontier.Hom.Inj.matching_project
#print axioms TensorFrontier.Hom.Inj.pool_leading
#print axioms TensorFrontier.Hom.Inj.selectors
#print axioms TensorFrontier.Hom.Rectangular.Biclique.counterexample
#print axioms TensorFrontier.Hom.Rectangular.Biclique.deletion
#print axioms TensorFrontier.Hom.Rectangular.OnePattern.cheap
#print axioms TensorFrontier.Hom.Rectangular.OnePattern.criterion
#print axioms TensorFrontier.Hom.Rectangular.OnePattern.lower
#print axioms TensorFrontier.Hom.Rectangular.OnePattern.necessary
#print axioms TensorFrontier.Hom.Rectangular.OnePattern.upper
#print axioms TensorFrontier.Hom.Rectangular.Padding.matching
#print axioms TensorFrontier.Hom.Rectangular.Padding.normalize
#print axioms TensorFrontier.Hom.Rectangular.SmallOrbits.width
#print axioms TensorFrontier.Hom.Rectangular.Square.hom
#print axioms TensorFrontier.Hom.Rectangular.Square.preserve
#print axioms TensorFrontier.Hom.Rectangular.classification
#print axioms TensorFrontier.Hom.Rectangular.criterion
#print axioms TensorFrontier.Hom.Rectangular.thin_symmetric
#print axioms TensorFrontier.Hom.Sym.Action.support_bound
#print axioms TensorFrontier.Hom.Sym.product_of_powers
#print axioms TensorFrontier.Hom.actual_degree
#print axioms TensorFrontier.Hom.small_side_support
#print axioms TensorFrontier.Moments.high_nonzero
#print axioms TensorFrontier.Moments.sparse
#print axioms TensorFrontier.Moments.zero_pattern
#print axioms TensorFrontier.Polygon.conjecture_10_3_metric
#print axioms TensorFrontier.Polygon.max_m
#print axioms TensorFrontier.Polygon.selection_all
#print axioms TensorFrontier.Robust.boxes
#print axioms TensorFrontier.Robust.three_load
#print axioms TensorFrontier.Robust.variance_lower
#print axioms TensorFrontier.Route.Critical.sequence
#print axioms TensorFrontier.Route.Transversal.choose_rows
#print axioms TensorFrontier.Route.menger
#print axioms TensorFrontier.Route.reroute
#print axioms TensorFrontier.inner_cat_zero
