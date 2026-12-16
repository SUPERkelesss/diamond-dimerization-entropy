import DiamondDimerizationEntropy

-- Inspect the complete types and transitive axiom dependencies.
open DiamondDimerizationEntropy

#check Dimer.puncture_one
#check Dimer.puncture_many
#check Dimer.cubic_open_bound
#check Dimer.port_negative
#check Dimer.priced_join_lower
#check Reflection.integrated_plane_moment
#check ReflectedLaw.square
#check ReflectedLaw.moment
#check Corner.wedge_zero
#check Cylinder.unique
#check Patch.order
#check Patch.compare
#check DimerFan.fan
#check CornerLimit.small_barrier
#check Corner.plane_clearance
#check Corner.response_lower
#check Honeycomb.zero_response
#check StripFlux.estimate
#check StripFlux.incompatible
#check Insertion.corner_test
#check Corner.corner_limit
#check Corner.flip_limit
#check ClosedIce.perfect_iff
#check OpenRouting.card_full
#check TorusCount.cubic_trace
#check TorusCount.hexagonal_trace
#check Rewire.log_bound
#check ThermodynamicLimit.valid
#check BulkRigidity.weak
#check PairGraph.contact_unique
#check PairGraph.entropy_strict
#check PairGraph.entropy_edge
#check PairGraph.entropy_center
#check Replica.Positive.submod
#check FiniteLaw.window_gain
#check OpenSheets.selected
#check CayleyCut.Simple.cut
#check CubicWindow.tiles
#check CubicWindow.Chart.double
#check CubicWindow.finite_test
#check Blocks.prepare
#check Blocks.finite_logs
#check Blocks.open_score
#check Blocks.pinned_score
#check Mesh.upper
#check Mesh.lower
#check Mesh.free_to_sealed
#check Mesh.moment
#check Mesh.rules
#check Mesh.replace_tail
#check Mesh.switch_value
#check Mesh.switch_surface
#check Slow.reference.shift
#check DimerCost.pick_continuous
#check DimerCost.curvature
#check DimerCost.cost
#check DimerCost.lift
#check DimerCost.F_only
#check DiamondBackground.rho_small
#check Localize.Plan.localize
#check DiamondBackground.vertical_control
#check Fast.sealing
#check Fast.localized
#check Slow.trace_scale
#check Slow.stage
#check Fast.LimitData.lower
#check Fast.LimitData.nonpositive
#check Fast.LimitData.triangle_ae
#check TriangleHeight.Feasible.secant
#check TriangleHeight.Secant.feasible
#check Fast.trial_mem
#check Fast.roll_price
#check Fast.recovery
#check Fast.forced_match
#check Fast.supply
#check Fast.probes
#check Fast.attain
#check DimerPlane.Solved.minimizer
#check DimerPlane.Solved.unique
#check DimerPlane.Solved.symmetric
#check DimerPlane.Solved.repeat_scale
#check DimerPlane.tooth_decreasing
#check DimerPlane.Solved.near
#check DimerPlane.Solved.rectangle
#check DimerPlane.Solved.observation
#check DimerPlane.tooth_data
#check DimerPlane.impossible
#check ThermodynamicLimit.sIc_lt_sIh
#check Network.perfect_chosen
#check Network.matchingEquiv
#check Network.count_graph
#check Diamond.bonds
#check Diamond.simple
#check Diamond.atom_counts
#check Diamond.count_cubic
#check Diamond.count_hexagonal
#check Diamond.graph_rates
#check Diamond.count_pos
#check Diamond.joint_limits
#check Diamond.strict_matching_entropy
#check Diamond.positive_log_ratio
#check Diamond.uniform_growth
#check CompleteCells.count_one
#check CompleteCells.zero_rate
#check Translation.bonds
#check Translation.ic_distinct
#check Translation.ih_distinct
#check Translation.simple
#check Translation.small_bad
#check Translation.seam_rate
#check Translation.rect_rate
#check Translation.bound
#check Translation.graph_limit
#check Translation.expanding_iff
#check Translation.quotient_limit
#check Translation.strict_quotient_entropy
#check Translation.finite_error
#check DimerPlane.obtain_solution
#check DimerPlane.Solved.nonpositive
#check DimerPlane.Solved.excludes_insertion
#check CompleteCells.open_limit
#check Translation.expanding_example
#check Translation.atom_growth
#check Crystal.euclidean
#check Crystal.cubic_valid
#check Crystal.hexagonal_valid
#check Crystal.cubic_translation
#check Crystal.hexagonal_translation
#check Crystal.exact_length
#check Crystal.separation
#check Crystal.opposite
#check Crystal.map_nearest
#check Crystal.periodic_eq
#check Crystal.strict_geometric_entropy

#print axioms Dimer.puncture_one
#print axioms Dimer.puncture_many
#print axioms Dimer.cubic_open_bound
#print axioms Dimer.port_negative
#print axioms Dimer.priced_join_lower
#print axioms Reflection.integrated_plane_moment
#print axioms ReflectedLaw.square
#print axioms ReflectedLaw.moment
#print axioms Corner.wedge_zero
#print axioms Cylinder.unique
#print axioms Patch.order
#print axioms Patch.compare
#print axioms DimerFan.fan
#print axioms CornerLimit.small_barrier
#print axioms Corner.plane_clearance
#print axioms Corner.response_lower
#print axioms Honeycomb.zero_response
#print axioms StripFlux.estimate
#print axioms StripFlux.incompatible
#print axioms Insertion.corner_test
#print axioms Corner.corner_limit
#print axioms Corner.flip_limit
#print axioms ClosedIce.perfect_iff
#print axioms OpenRouting.card_full
#print axioms TorusCount.cubic_trace
#print axioms TorusCount.hexagonal_trace
#print axioms Rewire.log_bound
#print axioms ThermodynamicLimit.valid
#print axioms BulkRigidity.weak
#print axioms PairGraph.contact_unique
#print axioms PairGraph.entropy_strict
#print axioms PairGraph.entropy_edge
#print axioms PairGraph.entropy_center
#print axioms Replica.Positive.submod
#print axioms FiniteLaw.window_gain
#print axioms OpenSheets.selected
#print axioms CayleyCut.Simple.cut
#print axioms CubicWindow.tiles
#print axioms CubicWindow.Chart.double
#print axioms CubicWindow.finite_test
#print axioms Blocks.prepare
#print axioms Blocks.finite_logs
#print axioms Blocks.open_score
#print axioms Blocks.pinned_score
#print axioms Mesh.upper
#print axioms Mesh.lower
#print axioms Mesh.free_to_sealed
#print axioms Mesh.moment
#print axioms Mesh.rules
#print axioms Mesh.replace_tail
#print axioms Mesh.switch_value
#print axioms Mesh.switch_surface
#print axioms Slow.reference.shift
#print axioms DimerCost.pick_continuous
#print axioms DimerCost.curvature
#print axioms DimerCost.cost
#print axioms DimerCost.lift
#print axioms DimerCost.F_only
#print axioms DiamondBackground.rho_small
#print axioms Localize.Plan.localize
#print axioms DiamondBackground.vertical_control
#print axioms Fast.sealing
#print axioms Fast.localized
#print axioms Slow.trace_scale
#print axioms Slow.stage
#print axioms Fast.LimitData.lower
#print axioms Fast.LimitData.nonpositive
#print axioms Fast.LimitData.triangle_ae
#print axioms TriangleHeight.Feasible.secant
#print axioms TriangleHeight.Secant.feasible
#print axioms Fast.trial_mem
#print axioms Fast.roll_price
#print axioms Fast.recovery
#print axioms Fast.forced_match
#print axioms Fast.supply
#print axioms Fast.probes
#print axioms Fast.attain
#print axioms DimerPlane.Solved.minimizer
#print axioms DimerPlane.Solved.unique
#print axioms DimerPlane.Solved.symmetric
#print axioms DimerPlane.Solved.repeat_scale
#print axioms DimerPlane.tooth_decreasing
#print axioms DimerPlane.Solved.near
#print axioms DimerPlane.Solved.rectangle
#print axioms DimerPlane.Solved.observation
#print axioms DimerPlane.tooth_data
#print axioms DimerPlane.impossible
#print axioms ThermodynamicLimit.sIc_lt_sIh
#print axioms Network.perfect_chosen
#print axioms Network.matchingEquiv
#print axioms Network.count_graph
#print axioms Diamond.bonds
#print axioms Diamond.simple
#print axioms Diamond.atom_counts
#print axioms Diamond.count_cubic
#print axioms Diamond.count_hexagonal
#print axioms Diamond.graph_rates
#print axioms Diamond.count_pos
#print axioms Diamond.joint_limits
#print axioms Diamond.strict_matching_entropy
#print axioms Diamond.positive_log_ratio
#print axioms Diamond.uniform_growth
#print axioms CompleteCells.count_one
#print axioms CompleteCells.zero_rate
#print axioms Translation.bonds
#print axioms Translation.ic_distinct
#print axioms Translation.ih_distinct
#print axioms Translation.simple
#print axioms Translation.small_bad
#print axioms Translation.seam_rate
#print axioms Translation.rect_rate
#print axioms Translation.bound
#print axioms Translation.graph_limit
#print axioms Translation.expanding_iff
#print axioms Translation.quotient_limit
#print axioms Translation.strict_quotient_entropy
#print axioms Translation.finite_error
#print axioms DimerPlane.obtain_solution
#print axioms DimerPlane.Solved.nonpositive
#print axioms DimerPlane.Solved.excludes_insertion
#print axioms CompleteCells.open_limit
#print axioms Translation.expanding_example
#print axioms Translation.atom_growth
#print axioms Crystal.euclidean
#print axioms Crystal.cubic_valid
#print axioms Crystal.hexagonal_valid
#print axioms Crystal.cubic_translation
#print axioms Crystal.hexagonal_translation
#print axioms Crystal.exact_length
#print axioms Crystal.separation
#print axioms Crystal.opposite
#print axioms Crystal.map_nearest
#print axioms Crystal.periodic_eq
#print axioms Crystal.strict_geometric_entropy
