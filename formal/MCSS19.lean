module
public import MCSSStatementBase

public import Full
public import ClosingStatement
public import ContextBounds
public import EqualMass
public import FourMixed
public import FractionalTime
public import IntegerBudget
public import JointAxis
public import KawskiEquations
public import LocalFinite
public import LowEstimates
public import LowMinimal
public import OffCenter
public import OriginalMoments
public import RadiusComparison
public import ReducedCoarse
public import ReferenceTable

@[expose] public section

/-! MCSS, 19-page revision. Importing Full preserves all baseline results.
Print the transitive axioms of the named theorems in the additional modules.
The whole safe declaration inventory is exported, including auxiliary proofs. -/
set_option autoImplicit false

-- AccessExact
#print axioms Switching.Access.reverse_finish
#print axioms Switching.Access.exact_near
#print axioms Switching.Access.interior_transfer

-- Accessible
#print axioms Switching.Access.travel_mono
#print axioms Switching.Access.Patch.maximal
#print axioms Switching.Access.open_patch
#print axioms Switching.Access.local_access

-- AccessibleLie
#print axioms Switching.Access.Generated.neg
#print axioms Switching.Access.Generated.sub
#print axioms Switching.Access.Generated.reversed
#print axioms Switching.Access.FullRank.reversed
#print axioms Switching.Access.Tangent.add
#print axioms Switching.Access.Tangent.scale
#print axioms Switching.Access.analytic_bracket
#print axioms Switching.Access.Generated.analytic
#print axioms Switching.Access.lifted_diff
#print axioms Switching.Access.Tangent.bracket
#print axioms Switching.Access.Generated.tangent

-- AccessibleLift
#print axioms Switching.Access.chart_left
#print axioms Switching.Access.tangent_of_range
#print axioms Switching.Access.patch_interior

-- AccessiblePatch
#print axioms Switching.Access.Patch.regular
#print axioms Switching.Access.Patch.injective
#print axioms Switching.Access.Patch.window
#print axioms Switching.Access.dimensions_bdd
#print axioms Switching.Access.enters
#print axioms Switching.Access.dimensions_start
#print axioms Switching.Access.Patch.enlarge

-- AccessibleStep
#print axioms Switching.Access.Ready.field
#print axioms Switching.Access.Ready.analytic
#print axioms Switching.Access.Ready.starts
#print axioms Switching.Access.Ready.velocity
#print axioms Switching.Access.Ready.arcs
#print axioms Switching.Access.ready_near
#print axioms Switching.Access.Ready.extra_analytic
#print axioms Switching.Access.extra_deriv
#print axioms Switching.Access.extra_injective
#print axioms Switching.Access.nearby_injective

-- ActiveDuration
#print axioms Switching.Two.Paper.PinnedArc.calibrated
#print axioms Switching.Two.Paper.Sampled.calibrated
#print axioms Switching.Two.Paper.Simple.calibrated
#print axioms Switching.Two.Paper.paired_clock
#print axioms Switching.Two.Paper.Realization.active_time

-- AxisLimsup
#print axioms Switching.Two.Paper.Record.strict
#print axioms Switching.Two.Paper.Record.realized
#print axioms Switching.Two.Paper.Record.sub
#print axioms Switching.Two.Paper.physical_limsup
#print axioms Switching.Two.Paper.compare_limsup
#print axioms Switching.Two.Paper.select_unrestricted
#print axioms Switching.Two.Paper.AxisSequence.finite_record

-- ClockLabels
#print axioms Switching.Two.Reduction.prepend_labels
#print axioms Switching.Two.Reduction.counts_by_label
#print axioms Switching.Two.Reduction.change_clock

-- ClosingStatement
#print axioms Switching.Two.Paper.ClosingLaw.depth
#print axioms Switching.Two.Paper.affine_close
#print axioms Switching.Two.Paper.quadratic_close
#print axioms Switching.Two.Paper.family_close

-- ContextBounds
#print axioms Switching.Physical.signed_pair
#print axioms Switching.Physical.drift_zero
#print axioms Switching.Physical.projected_quadratic
#print axioms Switching.Physical.long_piece

-- CriticalBudget
#print axioms Switching.Physical.Law.eventually_positive
#print axioms Switching.Physical.Law.previous
#print axioms Switching.Physical.Law.threshold
#print axioms Switching.Physical.Law.halving
#print axioms Switching.Physical.Law.power_ball
#print axioms Switching.Physical.half_pair
#print axioms Switching.Physical.half_affine
#print axioms Switching.Physical.half_quadratic

-- EqualMass
#print axioms Switching.Two.Smoothing.node_zero
#print axioms Switching.Two.Smoothing.node_one
#print axioms Switching.Two.Smoothing.node_strict
#print axioms Switching.Two.Smoothing.primitive
#print axioms Switching.Two.Smoothing.node_mass
#print axioms Switching.Two.Smoothing.equal_mass

-- ExtendedBudget
#print axioms Switching.Physical.minBudget_finite
#print axioms Switching.Physical.minBudget_top
#print axioms Switching.Physical.minBudget_le
#print axioms Switching.Physical.Genuine.minBudget_eq
#print axioms Switching.Physical.minBudget_pc
#print axioms Switching.Physical.all_changes
#print axioms Switching.Physical.allowed_nat
#print axioms Switching.Physical.allowed_top
#print axioms Switching.Physical.allowed_sub
#print axioms Switching.Physical.allowed_pc
#print axioms Switching.Physical.ballRadius_pc
#print axioms Switching.Physical.ballRadius_real
#print axioms Switching.Physical.Law.locally_bounded

-- FixedModel
#print axioms Switching.Two.Paper.TypedSample.fixed_model
#print axioms Switching.Two.Paper.SamplingLaw.two_columns
#print axioms Switching.Two.Paper.signed_examples

-- FourMixed
#print axioms Switching.Physical.four_budgets
#print axioms Switching.Physical.four_profile
#print axioms Switching.Physical.four_mixed
#print axioms Switching.Physical.p_derivative

-- FractionalTime
#print axioms Switching.Two.Paper.fraction
#print axioms Switching.Two.Paper.Arc.interval
#print axioms Switching.Two.Paper.EndCell.tracks
#print axioms Switching.Two.Paper.Straight.tracks
#print axioms Switching.Two.Paper.Reference.fractions

-- IntegerBudget
#print axioms Switching.Physical.floor_limit
#print axioms Switching.Physical.Law.integer_tests

-- IntegralJoin
#print axioms Switching.Two.Leg.integral_join

-- JointAxis
#print axioms Switching.Two.Paper.Normal.joint_axis
#print axioms Switching.Two.Paper.affine_joint_axis
#print axioms Switching.Two.Paper.quadratic_joint_axis
#print axioms Switching.Two.Paper.family_joint_axis

-- KawskiBounded
#print axioms Switching.Access.Kawski.Input.representative
#print axioms Switching.Access.Kawski.bounded_eq
#print axioms Switching.Access.Kawski.prescribed_bounded

-- KawskiCell
#print axioms Switching.Access.Kawski.level_succ
#print axioms Switching.Access.Kawski.level_mono
#print axioms Switching.Access.Kawski.cell
#print axioms Switching.Access.Kawski.climb

-- KawskiComparison
#print axioms Switching.Access.Kawski.pc_obstruction
#print axioms Switching.Access.Kawski.endpoint_sub
#print axioms Switching.Access.Kawski.no_uniform
#print axioms Switching.Access.Kawski.comparison
#print axioms Switching.Access.Kawski.same_sign
#print axioms Switching.Access.Kawski.two_pieces

-- KawskiControl
#print axioms Switching.Access.Kawski.pair_cont
#print axioms Switching.Access.Kawski.D_eq
#print axioms Switching.Access.Kawski.prescribed_time
#print axioms Switching.Access.Kawski.approximation
#print axioms Switching.Access.Kawski.interior_recovery
#print axioms Switching.Access.Kawski.two_field_stlc

-- KawskiCosts
#print axioms Switching.Access.Kawski.mesh_choice
#print axioms Switching.Access.Kawski.both_sides

-- KawskiEquations
#print axioms Switching.Access.Kawski.Solves.input
#print axioms Switching.Access.Kawski.ode_eq
#print axioms Switching.Access.Kawski.prescribed_ode

-- KawskiExact
#print axioms Switching.Access.Kawski.Move.endpoint
#print axioms Switching.Access.Kawski.Move.bound
#print axioms Switching.Access.Kawski.at_time

-- KawskiHorizontal
#print axioms Switching.Access.Kawski.swing
#print axioms Switching.Access.Kawski.third_coordinate
#print axioms Switching.Access.Kawski.cube
#print axioms Switching.Access.Kawski.adjust
#print axioms Switching.Access.Kawski.horizontal

-- KawskiInput
#print axioms Switching.Access.Kawski.Input.meas
#print axioms Switching.Access.Kawski.Input.bound
#print axioms Switching.Access.Kawski.Input.cont
#print axioms Switching.Access.Kawski.Input.start
#print axioms Switching.Access.Kawski.Input.integral
#print axioms Switching.Access.Kawski.Input.project
#print axioms Switching.Access.Kawski.Input.component
#print axioms Switching.Access.Kawski.Input.curve
#print axioms Switching.Access.Kawski.sign_obstruction

-- KawskiIntegral
#print axioms Switching.Access.Kawski.ac_pair
#print axioms Switching.Access.Kawski.primitive_ac
#print axioms Switching.Access.Kawski.rhs_integrable
#print axioms Switching.Access.Kawski.Input.solves

-- KawskiLinear
#print axioms Switching.Access.Kawski.Alternating.later
#print axioms Switching.Access.Kawski.Alternating.shift
#print axioms Switching.Access.Kawski.Limited.join

-- KawskiMove
#print axioms Switching.Access.Kawski.pair_reg
#print axioms Switching.Access.Kawski.pair_one
#print axioms Switching.Access.Kawski.velocity_eq
#print axioms Switching.Access.Kawski.weight
#print axioms Switching.Access.Kawski.Move.stay
#print axioms Switching.Access.Kawski.Move.join
#print axioms Switching.Access.Kawski.move_of_solution
#print axioms Switching.Access.Kawski.hold
#print axioms Switching.Access.Kawski.cost_bound

-- KawskiObstacle
#print axioms Switching.Access.Kawski.Curve.ht
#print axioms Switching.Access.Kawski.Curve.y₀
#print axioms Switching.Access.Kawski.Curve.w₀
#print axioms Switching.Access.Kawski.Curve.bound
#print axioms Switching.Access.Kawski.Curve.cy
#print axioms Switching.Access.Kawski.Curve.cz
#print axioms Switching.Access.Kawski.Curve.cw
#print axioms Switching.Access.Kawski.Curve.dy
#print axioms Switching.Access.Kawski.Curve.dz
#print axioms Switching.Access.Kawski.Curve.dw
#print axioms Switching.Access.Kawski.Curve.second
#print axioms Switching.Access.Kawski.Curve.front
#print axioms Switching.Access.Kawski.Curve.obstacle

-- KawskiPieces
#print axioms Switching.Access.Kawski.first_linear
#print axioms Switching.Access.Kawski.controlled
#print axioms Switching.Access.Kawski.driven_input
#print axioms Switching.Access.Kawski.piece_bound

-- KawskiPotential
#print axioms Switching.Access.Kawski.Front.cy
#print axioms Switching.Access.Kawski.Front.cz
#print axioms Switching.Access.Kawski.Front.cw
#print axioms Switching.Access.Kawski.Front.dy
#print axioms Switching.Access.Kawski.Front.dz
#print axioms Switching.Access.Kawski.Front.dw
#print axioms Switching.Access.Kawski.Front.mono
#print axioms Switching.Access.Kawski.Front.half
#print axioms Switching.Access.Kawski.Front.sign

-- KawskiSigns
#print axioms Switching.Access.Kawski.Alternating.initial
#print axioms Switching.Access.Kawski.Alternating.extend
#print axioms Switching.Access.Kawski.Alternating.weaken
#print axioms Switching.Access.Kawski.Alternating.prepend
#print axioms Switching.Access.Kawski.sum_signs

-- KawskiTriangle
#print axioms Switching.Access.Kawski.rise
#print axioms Switching.Access.Kawski.fall
#print axioms Switching.Access.Kawski.up_down_bound
#print axioms Switching.Access.Kawski.triangle

-- KawskiVertical
#print axioms Switching.Access.Kawski.tune
#print axioms Switching.Access.Kawski.vertical_interval

-- KawskiYoung
#print axioms Switching.Access.Kawski.increasing
#print axioms Switching.Access.Kawski.weighted_cubic
#print axioms Switching.Access.Kawski.young

-- LocalAction
#print axioms Switching.Access.Produces.reg
#print axioms Switching.Access.Produces.starts
#print axioms Switching.Access.Produces.paths
#print axioms Switching.Access.rectangle
#print axioms Switching.Access.Produces.lim
#print axioms Switching.Access.Produces.chain
#print axioms Switching.Access.Produces.change

-- LocalCentered
#print axioms Switching.Access.face_reg
#print axioms Switching.Access.slice_reg
#print axioms Switching.Access.Reversible.near
#print axioms Switching.Access.expand_immersed
#print axioms Switching.Access.choose_step
#print axioms Switching.Access.immersions

-- LocalDeterminant
#print axioms Switching.Access.column
#print axioms Switching.Access.jac_iff
#print axioms Switching.Access.analytic_det
#print axioms Switching.Access.jac_analytic

-- LocalFinite
#print axioms Switching.Access.implicit_fiber
#print axioms Switching.Access.Selected.finite
#print axioms Switching.Access.fixed_time_bound
#print axioms Switching.Access.fixed_time_switches

-- LocalIncrease
#print axioms Switching.Access.expand_reverse
#print axioms Switching.Access.face_expand
#print axioms Switching.Access.translated
#print axioms Switching.Access.deriv_after
#print axioms Switching.Access.raise
#print axioms Switching.Access.inverse_deriv

-- LocalInvariant
#print axioms Switching.Access.invariant_arc
#print axioms Switching.Access.invariant_trip
#print axioms Switching.Access.conserved

-- LocalPositive
#print axioms Switching.Access.split_near
#print axioms Switching.Access.positive_shift
#print axioms Switching.Access.select

-- LocalSigned
#print axioms Switching.Access.Reversible.forward
#print axioms Switching.Access.Reversible.backward
#print axioms Switching.Access.Reversible.left
#print axioms Switching.Access.Reversible.right
#print axioms Switching.Access.Reversible.symm
#print axioms Switching.Access.Produces.signed
#print axioms Switching.Access.cancel_chain
#print axioms Switching.Access.Reversible.chain
#print axioms Switching.Access.Reversible.change
#print axioms Switching.Access.reversible_empty
#print axioms Switching.Access.step_paths
#print axioms Switching.Access.one_step

-- LocalTransverse
#print axioms Switching.Access.defect_estimate
#print axioms Switching.Access.transverse

-- LocalUnique
#print axioms Switching.Low.unique_near
#print axioms Switching.Low.flow_inverse
#print axioms Switching.Low.Regular.path_unique

-- LowAlternative
#print axioms Switching.Low.no_dip_gap
#print axioms Switching.Low.no_dip_stationary
#print axioms Switching.Low.no_dip_vertical
#print axioms Switching.Low.no_dip_side
#print axioms Switching.Low.no_dip_guard

-- LowAsymptotic
#print axioms Switching.Low.inserted_height

-- LowAverage
#print axioms Switching.Low.reach_average
#print axioms Switching.Low.small_rectangle

-- LowAxis
#print axioms Switching.Low.Out.along
#print axioms Switching.Low.Inward.along
#print axioms Switching.Low.flipX_apply
#print axioms Switching.Low.flipY_apply
#print axioms Switching.Low.flipX_back
#print axioms Switching.Low.flipY_back
#print axioms Switching.Low.push_zero
#print axioms Switching.Low.Axis.flip_x
#print axioms Switching.Low.Axis.flip_y
#print axioms Switching.Low.to_axis
#print axioms Switching.Low.no_span
#print axioms Switching.Low.negative_side
#print axioms Switching.Low.both_horizontal

-- LowBalance
#print axioms Switching.Low.open_orthant
#print axioms Switching.Low.convex_orthant
#print axioms Switching.Low.balance
#print axioms Switching.Low.positive_image

-- LowBarrier
#print axioms Switching.Low.Guard.local_control
#print axioms Switching.Low.clearance_deriv
#print axioms Switching.Low.arc_guard
#print axioms Switching.Low.trip_guard
#print axioms Switching.Low.Guard.obstruction

-- LowCardinality
#print axioms Switching.Low.Trip.relabel
#print axioms Switching.Low.short_relabel
#print axioms Switching.Low.same_germs
#print axioms Switching.Low.Covers.relabel
#print axioms Switching.Low.STLC.relabel
#print axioms Switching.Low.C1_distinct
#print axioms Switching.Low.C1_local

-- LowChart
#print axioms Switching.Low.chart_zero
#print axioms Switching.Low.chart_reg
#print axioms Switching.Low.Rect.along
#print axioms Switching.Low.Rect.hf
#print axioms Switching.Low.Rect.reg
#print axioms Switching.Low.Rect.zero
#print axioms Switching.Low.Rect.left
#print axioms Switching.Low.Rect.right
#print axioms Switching.Low.Rect.tangent
#print axioms Switching.Low.rect_exists
#print axioms Switching.Low.lim_zero
#print axioms Switching.Low.plane_lim
#print axioms Switching.Low.axis_lim
#print axioms Switching.Low.fst_lim
#print axioms Switching.Low.snd_lim
#print axioms Switching.Low.order_half
#print axioms Switching.Low.Rect.lim
#print axioms Switching.Low.Rect.axis
#print axioms Switching.Low.Rect.diff
#print axioms Switching.Low.Rect.sign
#print axioms Switching.Low.Rect.height_zero
#print axioms Switching.Low.Rect.height_reg
#print axioms Switching.Low.Rect.height_lim
#print axioms Switching.Low.Rect.height_deriv
#print axioms Switching.Low.Rect.time_lim
#print axioms Switching.Low.Rect.forward
#print axioms Switching.Low.Rect.backward

-- LowCone
#print axioms Switching.Low.Spans.columns
#print axioms Switching.Low.divide_plane
#print axioms Switching.Low.normalized_endpoint
#print axioms Switching.Low.solve_scaled

-- LowConvention
#print axioms Switching.Low.Towards.punctured
#print axioms Switching.Low.Punctured.nonempty
#print axioms Switching.Low.Punctured.nonempty_words
#print axioms Switching.Low.towards_uniform

-- LowCounts
#print axioms Switching.Low.Path.extend
#print axioms Switching.Low.exact_pieces
#print axioms Switching.Low.physical_path
#print axioms Switching.Low.physical_pieces
#print axioms Switching.Low.physical_all
#print axioms Switching.Low.physical_stlc
#print axioms Switching.Low.compact_nonempty
#print axioms Switching.Low.reach_eq
#print axioms Switching.Low.all_reach
#print axioms Switching.Low.physical_reach

-- LowCrossing
#print axioms Switching.Low.monomial_time
#print axioms Switching.Low.crossing_limit
#print axioms Switching.Low.insert_below
#print axioms Switching.Low.insert_coincident

-- LowDistance
#print axioms Switching.Low.insert_reg
#print axioms Switching.Low.relative_speed
#print axioms Switching.Low.horizontal_rate

-- LowEstimates
#print axioms Switching.Low.analytic_multiple
#print axioms Switching.Low.analytic_linear
#print axioms Switching.Low.Flat.quadratic
#print axioms Switching.Low.Rect.time_bound
#print axioms Switching.Low.Rect.correction
#print axioms Switching.Low.Parametric.length_bound

-- LowExcursion
#print axioms Switching.Low.Missing.flip_x
#print axioms Switching.Low.Missing.axis
#print axioms Switching.Low.Rect.to_axis
#print axioms Switching.Low.Missing.projection
#print axioms Switching.Low.Missing.above
#print axioms Switching.Low.trace_short
#print axioms Switching.Low.Missing.nonneg
#print axioms Switching.Low.Missing.gap

-- LowFamilies
#print axioms Switching.Low.family_time
#print axioms Switching.Low.Parametric.positive
#print axioms Switching.Low.Parametric.short
#print axioms Switching.Low.Parametric.one
#print axioms Switching.Low.Parametric.more
#print axioms Switching.Low.Parametric.mono
#print axioms Switching.Low.Path.unpush
#print axioms Switching.Low.Parametric.unpush

-- LowFlow
#print axioms Switching.Low.flow_eq
#print axioms Switching.Low.flow_analytic
#print axioms Switching.Low.flow_start
#print axioms Switching.Low.flow_zero
#print axioms Switching.Low.flow_lim
#print axioms Switching.Low.flow_deriv
#print axioms Switching.Low.flow_initial
#print axioms Switching.Low.flow_still
#print axioms Switching.Low.flow_tangent
#print axioms Switching.Low.flow_forward
#print axioms Switching.Low.flow_back
#print axioms Switching.Low.positive_cover

-- LowGerm
#print axioms Switching.Low.negative_lead
#print axioms Switching.Low.germ_sign
#print axioms Switching.Low.germ_le
#print axioms Switching.Low.germ_min
#print axioms Switching.Low.germ_max
#print axioms Switching.Low.log_deriv
#print axioms Switching.Low.slope_dominates
#print axioms Switching.Low.slope_control

-- LowGermCount
#print axioms Switching.Low.germ_representatives
#print axioms Switching.Low.C1_germs
#print axioms Switching.Low.C1_germ_lists

-- LowGlue
#print axioms Switching.Low.Smooth.zero
#print axioms Switching.Low.Smooth.slope
#print axioms Switching.Low.Smooth.c1
#print axioms Switching.Low.Smooth.nearby
#print axioms Switching.Low.glue_pos
#print axioms Switching.Low.glue_neg
#print axioms Switching.Low.glue_zero
#print axioms Switching.Low.sides
#print axioms Switching.Low.glue_c1
#print axioms Switching.Low.smooth_glue
#print axioms Switching.Low.Guard.upper
#print axioms Switching.Low.Guard.lower
#print axioms Switching.Low.Guard.pos
#print axioms Switching.Low.Guard.safe
#print axioms Switching.Low.Guard.graph_c1
#print axioms Switching.Low.guard_sides
#print axioms Switching.Low.Missing.guard

-- LowHitting
#print axioms Switching.Low.Rect.time_reg
#print axioms Switching.Low.Rect.time_zero
#print axioms Switching.Low.Rect.go
#print axioms Switching.Low.Rect.hit
#print axioms Switching.Low.Orbit.starting
#print axioms Switching.Low.Parametric.to_axis
#print axioms Switching.Low.Dip.interval
#print axioms Switching.Low.Dip.unflip

-- LowHull
#print axioms Switching.Low.generator
#print axioms Switching.Low.cone_add
#print axioms Switching.Low.cone_smul
#print axioms Switching.Low.cone_sign
#print axioms Switching.Low.spans_iff
#print axioms Switching.Low.Pointed.convex
#print axioms Switching.Low.Pointed.separate
#print axioms Switching.Low.STLC.line_in_cone
#print axioms Switching.Low.Axis.horizontal
#print axioms Switching.Low.Axis.cone
#print axioms Switching.Low.STLC.plane_cases

-- LowInsertion
#print axioms Switching.Low.slices
#print axioms Switching.Low.upper_range
#print axioms Switching.Low.insert_family
#print axioms Switching.Low.Missing.stationary

-- LowInverse
#print axioms Switching.Low.analytic_eval
#print axioms Switching.Low.analytic_fst
#print axioms Switching.Low.analytic_snd
#print axioms Switching.Low.analytic_inverse
#print axioms Switching.Low.OperatorEquation.analytic_change
#print axioms Switching.Low.OperatorEquation.solve
#print axioms Switching.Low.implicit_id

-- LowLeading
#print axioms Switching.Low.leading_limit
#print axioms Switching.Low.positive_lead
#print axioms Switching.Low.compare_orders

-- LowLine
#print axioms Switching.Low.sign_right
#print axioms Switching.Low.neg_right
#print axioms Switching.Low.lower_range
#print axioms Switching.Low.both_sides
#print axioms Switching.Low.line_signs
#print axioms Switching.Low.one_piece
#print axioms Switching.Low.line

-- LowLists
#print axioms Switching.Low.Arc.seg
#print axioms Switching.Low.Path.positive
#print axioms Switching.Low.Path.append
#print axioms Switching.Low.Segment.split
#print axioms Switching.Low.Segment.join
#print axioms Switching.Low.Path.trip
#print axioms Switching.Low.Trip.list
#print axioms Switching.Low.list_iff
#print axioms Switching.Low.all_iff

-- LowMinimal
#print axioms Switching.Low.one_segment
#print axioms Switching.Low.one_curve
#print axioms Switching.Low.constant_spans
#print axioms Switching.Low.constant_bound
#print axioms Switching.Low.two_germs
#print axioms Switching.Low.minimal_failure

-- LowMoving
#print axioms Switching.Low.mix_le
#print axioms Switching.Low.le_mix
#print axioms Switching.Low.abs_mix
#print axioms Switching.Low.mix_near
#print axioms Switching.Low.mix_slope
#print axioms Switching.Low.moving_active
#print axioms Switching.Low.moving_still
#print axioms Switching.Low.Side.uniform

-- LowOperator
#print axioms Switching.Low.Superposition.liftMap_bound
#print axioms Switching.Low.Superposition.radius
#print axioms Switching.Low.Superposition.analytic
#print axioms Switching.Low.Average.extPath_cont
#print axioms Switching.Low.Average.extPath_int
#print axioms Switching.Low.analytic_scale_first
#print axioms Switching.Low.scale_first_zero
#print axioms Switching.Low.LocalODE.Solver.regular
#print axioms Switching.Low.LocalODE.Solver.start
#print axioms Switching.Low.LocalODE.Solver.solves
#print axioms Switching.Low.LocalODE.Solver.unique
#print axioms Switching.Low.LocalODE.solver

-- LowOrbit
#print axioms Switching.Low.Flat.reg
#print axioms Switching.Low.Flat.zero
#print axioms Switching.Low.Flat.slope
#print axioms Switching.Low.Orbit.toFlat
#print axioms Switching.Low.Orbit.equation
#print axioms Switching.Low.Orbit.returns
#print axioms Switching.Low.Flat.lim
#print axioms Switching.Low.Rect.level
#print axioms Switching.Low.trace_zero
#print axioms Switching.Low.trace_reg
#print axioms Switching.Low.trace_lim
#print axioms Switching.Low.Rect.orbit
#print axioms Switching.Low.orbit_exists
#print axioms Switching.Low.Orbit.outward

-- LowPlane
#print axioms Switching.Low.guard_excludes
#print axioms Switching.Low.analytic_excursion
#print axioms Switching.Low.both_excursions
#print axioms Switching.Low.lower_interval
#print axioms Switching.Low.lower_interval_fixed
#print axioms Switching.Low.vertical
#print axioms Switching.Low.extend_axis
#print axioms Switching.Low.four_pieces
#print axioms Switching.Low.axis_five
#print axioms Switching.Low.nonempty_labels
#print axioms Switching.Low.plane
#print axioms Switching.Low.proposition_C1

-- LowPointed
#print axioms Switching.Low.mvt
#print axioms Switching.Low.Trip.weight_nonneg
#print axioms Switching.Low.Trip.deviation
#print axioms Switching.Low.local_lip
#print axioms Switching.Low.Trip.On.and
#print axioms Switching.Low.Regular.speeds
#print axioms Switching.Low.strict_margin
#print axioms Switching.Low.STLC.not_pointed

-- LowRate
#print axioms Switching.Low.residual_reg
#print axioms Switching.Low.rate_lip
#print axioms Switching.Low.Flat.slope_small
#print axioms Switching.Low.Flat.value_small
#print axioms Switching.Low.Flat.close
#print axioms Switching.Low.scalar_nonneg
#print axioms Switching.Low.scalar_fall

-- LowReturn
#print axioms Switching.Low.endpoint_list
#print axioms Switching.Low.Spans.coefficients
#print axioms Switching.Low.section_rank
#print axioms Switching.Low.Spans.returns
#print axioms Switching.Low.Spans.plane_cover

-- LowReverse
#print axioms Switching.Low.Segment.reverse
#print axioms Switching.Low.Path.reverse
#print axioms Switching.Low.reverse_path
#print axioms Switching.Low.reverse_duration
#print axioms Switching.Low.Trip.reverse
#print axioms Switching.Low.changes_last
#print axioms Switching.Low.reverse_changes

-- LowScaledRate
#print axioms Switching.Low.quarter_lim
#print axioms Switching.Low.quarter_sign
#print axioms Switching.Low.quarter_small
#print axioms Switching.Low.horizontal_ratio
#print axioms Switching.Low.moved_abscissa
#print axioms Switching.Low.moved_power
#print axioms Switching.Low.paired_time

-- LowShort
#print axioms Switching.Low.pos_right
#print axioms Switching.Low.small
#print axioms Switching.Low.tiny
#print axioms Switching.Low.box
#print axioms Switching.Low.nr
#print axioms Switching.Low.bound_eventually
#print axioms Switching.Low.Arc.cont
#print axioms Switching.Low.Arc.deriv
#print axioms Switching.Low.Arc.move
#print axioms Switching.Low.Arc.stays
#print axioms Switching.Low.Trip.stays
#print axioms Switching.Low.Trip.On.mono
#print axioms Switching.Low.Trip.On.last
#print axioms Switching.Low.Trip.max
#print axioms Switching.Low.Regular.locality

-- LowSolution
#print axioms Switching.Low.LocalODE.restrict_norm
#print axioms Switching.Low.LocalODE.restrict_finish
#print axioms Switching.Low.LocalODE.Integral.restrict
#print axioms Switching.Low.LocalODE.Solver.analytic
#print axioms Switching.Low.LocalODE.Solver.zero
#print axioms Switching.Low.LocalODE.Solver.starts
#print axioms Switching.Low.LocalODE.Solver.partial_time
#print axioms Switching.Low.LocalODE.Solver.equation
#print axioms Switching.Low.LocalODE.Solver.integral
#print axioms Switching.Low.LocalODE.Solver.deriv

-- LowSpan
#print axioms Switching.Low.spent_cont
#print axioms Switching.Low.endpoint_analytic
#print axioms Switching.Low.endpoint_differential
#print axioms Switching.Low.endpoint_trip
#print axioms Switching.Low.Spans.covers

-- LowStationary
#print axioms Switching.Low.insert_lim
#print axioms Switching.Low.insert_horizontal
#print axioms Switching.Low.defect_deriv
#print axioms Switching.Low.defect_control
#print axioms Switching.Low.negative_power
#print axioms Switching.Low.insert_fall

-- LowSupport
#print axioms Switching.Low.Flat.sub
#print axioms Switching.Low.Orbit.out_support
#print axioms Switching.Low.Orbit.in_support
#print axioms Switching.Low.Flat.vertical
#print axioms Switching.Low.Side.left
#print axioms Switching.Low.Side.right
#print axioms Switching.Low.Side.gap
#print axioms Switching.Low.Side.active
#print axioms Switching.Low.Side.still
#print axioms Switching.Low.select_side
#print axioms Switching.Low.Missing.side

-- LowTests
#print axioms Switching.Low.first_piece
#print axioms Switching.Low.dip_vertical
#print axioms Switching.Low.dip_below
#print axioms Switching.Low.dip_direct
#print axioms Switching.Low.dip_insert

-- LowThreshold
#print axioms Switching.Low.Covers.localized
#print axioms Switching.Low.Covers.list_ball
#print axioms Switching.Low.Covers.switches
#print axioms Switching.Low.physical_uniform
#print axioms Switching.Low.C1_lists
#print axioms Switching.Low.C1_return
#print axioms Switching.Low.trivial_dimension
#print axioms Switching.Low.dimension_lower
#print axioms Switching.Low.at_least_two
#print axioms Switching.Low.least_dimension

-- LowWords
#print axioms Switching.Low.Arc.pos
#print axioms Switching.Low.Arc.start
#print axioms Switching.Low.Arc.finish
#print axioms Switching.Low.Arc.ode
#print axioms Switching.Low.Trip.nonneg
#print axioms Switching.Low.Trip.empty
#print axioms Switching.Low.Trip.positive
#print axioms Switching.Low.Trip.append
#print axioms Switching.Low.single_len
#print axioms Switching.Low.single_time
#print axioms Switching.Low.Short.zero
#print axioms Switching.Low.Short.mono
#print axioms Switching.Low.Short.add
#print axioms Switching.Low.Short.add'
#print axioms Switching.Low.Covers.mono
#print axioms Switching.Low.Covers.return_to_zero
#print axioms Switching.Low.Regular.push
#print axioms Switching.Low.Trip.map
#print axioms Switching.Low.STLC.push
#print axioms Switching.Low.Short.unpush
#print axioms Switching.Low.Covers.unpush

-- MCSSLaws
#print axioms Switching.Physical.CompleteLaw.original
#print axioms Switching.Physical.CompleteLaw.finite
#print axioms Switching.Physical.CompleteLaw.limit
#print axioms Switching.Physical.CompleteLaw.axis
#print axioms Switching.Physical.CompleteLaw.radii
#print axioms Switching.Physical.CompleteLaw.critical
#print axioms Switching.Physical.CompleteLaw.power
#print axioms Switching.Physical.Law.complete
#print axioms Switching.Physical.affine_complete
#print axioms Switching.Physical.quadratic_complete
#print axioms Switching.Physical.family_complete
#print axioms Switching.Physical.arbitrarily_high

-- MeanApproximation
#print axioms Switching.Relax.propagate
#print axioms Switching.Relax.Window.next
#print axioms Switching.Relax.Window.track
#print axioms Switching.Relax.Window.approx

-- MeanCell
#print axioms Switching.Relax.avg_bound
#print axioms Switching.Relax.Run.nonneg
#print axioms Switching.Relax.Run.cont
#print axioms Switching.Relax.Run.cells
#print axioms Switching.Relax.Cell.zero
#print axioms Switching.Relax.Cell.join
#print axioms Switching.Relax.sub_linear
#print axioms Switching.Relax.arc_run

-- MeanControl
#print axioms Switching.Relax.unit_integrable
#print axioms Switching.Relax.measurable_cell
#print axioms Switching.Relax.measurable_run

-- MeanDriven
#print axioms Switching.Relax.Driven.run
#print axioms Switching.Relax.Driven.meas
#print axioms Switching.Relax.Driven.range
#print axioms Switching.Relax.Driven.integral
#print axioms Switching.Relax.vel_integrable
#print axioms Switching.Relax.Driven.join
#print axioms Switching.Relax.arc_driven
#print axioms Switching.Relax.trip_driven
#print axioms Switching.Relax.pc_measurable

-- MeanJoin
#print axioms Switching.Relax.paste_left
#print axioms Switching.Relax.paste_right
#print axioms Switching.Relax.Run.paste
#print axioms Switching.Relax.trip_run

-- MeanPulse
#print axioms Switching.Relax.Window.pulse
#print axioms Switching.Relax.err_two
#print axioms Switching.Relax.Window.pulses

-- MeanTransfer
#print axioms Switching.Relax.measurable_approx
#print axioms Switching.Relax.mix_approx
#print axioms Switching.Relax.exact_sub
#print axioms Switching.Relax.sooner
#print axioms Switching.Relax.mixed_closure
#print axioms Switching.Relax.interior_closure
#print axioms Switching.Relax.mixed_interior
#print axioms Switching.Relax.measurable_interior

-- MeanWindow
#print axioms Switching.Relax.Window.radius
#print axioms Switching.Relax.Window.speed
#print axioms Switching.Relax.Window.coeff
#print axioms Switching.Relax.Window.room
#print axioms Switching.Relax.Window.clock
#print axioms Switching.Relax.Window.small
#print axioms Switching.Relax.Window.norm
#print axioms Switching.Relax.Window.lip
#print axioms Switching.Relax.Window.arc
#print axioms Switching.Relax.window
#print axioms Switching.Relax.Run.increment
#print axioms Switching.Relax.Window.stays
#print axioms Switching.Relax.Window.speed_bound

-- MixedLimit
#print axioms Switching.Physical.scaled_nat
#print axioms Switching.Physical.scaled_top
#print axioms Switching.Physical.limitProfile_top
#print axioms Switching.Physical.limitProfile_zero
#print axioms Switching.Physical.limitProfile_positive
#print axioms Switching.Physical.scaled_finite
#print axioms Switching.Physical.scaled_infinite
#print axioms Switching.Physical.Law.mixed
#print axioms Switching.Physical.Law.mixed_miss

-- MomentOnly
#print axioms Switching.Two.Paper.Selection.from_low
#print axioms Switching.Two.Paper.FiniteScale.bounded
#print axioms Switching.Two.Paper.count_bounded

-- MomentStatements
#print axioms Switching.Two.Paper.TraceLaw.moments41
#print axioms Switching.Two.Paper.Local42.of_budget
#print axioms Switching.Two.Paper.Normal.moments
#print axioms Switching.Two.Paper.affine_moments
#print axioms Switching.Two.Paper.quadratic_moments
#print axioms Switching.Two.Paper.family_moments

-- OffCenter
#print axioms Switching.Two.Paper.Blowup.three_physical
#print axioms Switching.Two.Paper.Blowup.off_center
#print axioms Switching.Two.Paper.Blowup.affine_off_center
#print axioms Switching.Two.Paper.Blowup.quadratic_off_center
#print axioms Switching.Two.Paper.Blowup.family_off_center

-- OriginOpen
#print axioms Switching.Two.Paper.Blowup.origin_map
#print axioms Switching.Two.Paper.Blowup.origin_open
#print axioms Switching.Two.Paper.Blowup.origin_box

-- OriginTarget
#print axioms Switching.Two.Paper.Blowup.offset_target
#print axioms Switching.Two.Paper.Blowup.origin_back
#print axioms Switching.Two.Paper.Blowup.offset_scale

-- OriginalMoments
#print axioms Switching.Two.Reduction.from_physical
#print axioms Switching.Two.Reduction.affine
#print axioms Switching.Two.Reduction.quadratic
#print axioms Switching.Two.Reduction.family

-- OriginalSequence
#print axioms Switching.Two.Reduction.read_tail

-- OriginalTrip
#print axioms Switching.Two.Reduction.original_trip

-- RadiusComparison
#print axioms Switching.Physical.inradius_interior
#print axioms Switching.Physical.comparison
#print axioms Switching.Physical.Comparison.transfer
#print axioms Switching.Physical.affine_compare
#print axioms Switching.Physical.quadratic_compare
#print axioms Switching.Physical.affine_transfer
#print axioms Switching.Physical.quadratic_transfer

-- RankAffine
#print axioms Switching.Access.AffineRank.B1_eq
#print axioms Switching.Access.AffineRank.B1_generated
#print axioms Switching.Access.AffineRank.B2_eq
#print axioms Switching.Access.AffineRank.B2_generated
#print axioms Switching.Access.AffineRank.B3_eq
#print axioms Switching.Access.AffineRank.B3_generated
#print axioms Switching.Access.AffineRank.B4_eq
#print axioms Switching.Access.AffineRank.B4_generated
#print axioms Switching.Access.AffineRank.at_zero
#print axioms Switching.Access.AffineRank.near_zero

-- RankComponents
#print axioms Switching.Access.coord_deriv
#print axioms Switching.Access.bracket_coord
#print axioms Switching.Access.bracket_three
#print axioms Switching.Access.rank_three

-- RankKawski
#print axioms Switching.Access.Kawski.drift_analytic
#print axioms Switching.Access.Kawski.analytic
#print axioms Switching.Access.Kawski.drift_generated
#print axioms Switching.Access.Kawski.g_generated
#print axioms Switching.Access.Kawski.components
#print axioms Switching.Access.Kawski.first_eq
#print axioms Switching.Access.Kawski.first_generated
#print axioms Switching.Access.Kawski.second_eq
#print axioms Switching.Access.Kawski.second_generated
#print axioms Switching.Access.Kawski.h_eq
#print axioms Switching.Access.Kawski.h_generated
#print axioms Switching.Access.Kawski.vertical_eq
#print axioms Switching.Access.Kawski.vertical_generated
#print axioms Switching.Access.Kawski.last_eq
#print axioms Switching.Access.Kawski.last_generated
#print axioms Switching.Access.Kawski.at_zero
#print axioms Switching.Access.Kawski.near_zero

-- RankNeighborhood
#print axioms Switching.Access.Generated.sum
#print axioms Switching.Access.FullRank.near

-- RankQuadratic
#print axioms Switching.Access.QuadraticRank.B1_eq
#print axioms Switching.Access.QuadraticRank.B1_generated
#print axioms Switching.Access.QuadraticRank.B2_eq
#print axioms Switching.Access.QuadraticRank.B2_generated
#print axioms Switching.Access.QuadraticRank.B3_eq
#print axioms Switching.Access.QuadraticRank.B3_generated
#print axioms Switching.Access.QuadraticRank.B4_eq
#print axioms Switching.Access.QuadraticRank.B4_generated
#print axioms Switching.Access.QuadraticRank.at_zero
#print axioms Switching.Access.QuadraticRank.near_zero

-- ReducedCoarse
#print axioms Switching.Two.Reduction.effective_coarse
#print axioms Switching.Two.Reduction.normal_coarse
#print axioms Switching.Two.Reduction.affine_coarse
#print axioms Switching.Two.Reduction.quadratic_coarse
#print axioms Switching.Two.Reduction.family_coarse

-- ReducedMoments
#print axioms Switching.Two.Reduction.any_cuts
#print axioms Switching.Two.Reduction.affine_cuts
#print axioms Switching.Two.Reduction.quadratic_cuts
#print axioms Switching.Two.Reduction.family_cuts

-- ReducedSchedule
#print axioms Switching.Two.Reduction.head
#print axioms Switching.Two.Reduction.jump_pack
#print axioms Switching.Two.Reduction.changes_cons
#print axioms Switching.Two.Reduction.prepend_count
#print axioms Switching.Two.Reduction.count
#print axioms Switching.Two.Reduction.live_schedule
#print axioms Switching.Two.Reduction.binary
#print axioms Switching.Two.Reduction.live_length
#print axioms Switching.Two.Reduction.switches

-- ReducedSequence
#print axioms Switching.Two.Reduction.Packed.ends
#print axioms Switching.Two.Reduction.Packed.length
#print axioms Switching.Two.Reduction.Packed.data
#print axioms Switching.Two.Reduction.pack_sequence
#print axioms Switching.Two.Reduction.Packed.finite
#print axioms Switching.Two.Reduction.Packed.sub
#print axioms Switching.Two.Reduction.Packed.moments
#print axioms Switching.Two.Reduction.Packed.scalar
#print axioms Switching.Two.Reduction.Packed.cost

-- ReducedTrip
#print axioms Switching.Two.Reduction.realise
#print axioms Switching.Two.Reduction.reduced
#print axioms Switching.Two.Reduction.paired

-- ReferenceClock
#print axioms Switching.Two.Paper.Calibrated.time
#print axioms Switching.Two.Paper.Calibrated.fixed
#print axioms Switching.Two.Paper.Calibrated.append
#print axioms Switching.Two.Paper.Calibrated.rebase
#print axioms Switching.Two.Paper.Calibrated.chain
#print axioms Switching.Two.Paper.EndArc.calibrated
#print axioms Switching.Two.Paper.BlendArc.calibrated
#print axioms Switching.Two.Paper.Tour.calibrated

-- ReferenceTable
#print axioms Switching.Two.Smoothing.affine_table_ref
#print axioms Switching.Two.Smoothing.verified_ref

-- SignedReference
#print axioms Switching.Two.Smoothing.ref_exponent
#print axioms Switching.Two.Smoothing.ref_negative
#print axioms Switching.Two.Smoothing.ref_profile
#print axioms Switching.Two.Smoothing.signed_gap
#print axioms Switching.Two.Smoothing.signed_limit

-- SmoothDepth
#print axioms Switching.Two.Paper.allocation_cast
#print axioms Switching.Two.Paper.physical_ratio
#print axioms Switching.Two.Paper.scaled_index
#print axioms Switching.Two.Paper.scaled_height

-- StrictCharge
#print axioms Switching.Two.Paper.charge_cast
#print axioms Switching.Two.Paper.strict_charge
#print axioms Switching.Two.Paper.Realization.strict_budget
#print axioms Switching.Two.Paper.SampleLaw.strict_recovery

-- StrictDensity
#print axioms Switching.Two.Density.strict_cost
#print axioms Switching.Two.Smoothing.equals_normalized
#print axioms Switching.Two.Smoothing.density_two
#print axioms Switching.Two.Smoothing.expense_eq
#print axioms Switching.Two.Smoothing.cost
#print axioms Switching.Two.Smoothing.vanishing
#print axioms Switching.Two.Smoothing.fixed

-- TurnRatio
#print axioms Switching.Two.Paper.ratio_bound
#print axioms Switching.Two.Paper.Data.turn_ratio
