import Main

/-! Every named declaration in the proof modules and its transitive axioms. -/


-- Statement
#check Tail41.independent
#print axioms Tail41.independent
#check Tail41.a
#print axioms Tail41.a
#check Tail41.Witness
#print axioms Tail41.Witness
#check Tail41.Target
#print axioms Tail41.Target

-- Bridge
#check Tail41.Tree
#print axioms Tail41.Tree
#check Tail41.Tree.edgeRel
#print axioms Tail41.Tree.edgeRel
#check Tail41.Tree.bridge
#print axioms Tail41.Tree.bridge
#check Tail41.Tree.embedL
#print axioms Tail41.Tree.embedL
#check Tail41.Tree.embedR
#print axioms Tail41.Tree.embedR
#check Tail41.Tree.central_edge
#print axioms Tail41.Tree.central_edge
#check Tail41.Tree.connected
#print axioms Tail41.Tree.connected
#check Tail41.Tree.cover
#print axioms Tail41.Tree.cover
#check Tail41.Tree.cover_surjective
#print axioms Tail41.Tree.cover_surjective
#check Tail41.Tree.bridge_tree
#print axioms Tail41.Tree.bridge_tree
#check Tail41.Tree.graft
#print axioms Tail41.Tree.graft
#check Tail41.Tree.dot
#print axioms Tail41.Tree.dot
#check Tail41.Tree.size_graft
#print axioms Tail41.Tree.size_graft
#check Tail41.Tree.size_dot
#print axioms Tail41.Tree.size_dot
#check Tail41.Tree.indep_iff
#print axioms Tail41.Tree.indep_iff
#check Tail41.Tree.indep_bridge
#print axioms Tail41.Tree.indep_bridge
#check Tail41.Tree.off
#print axioms Tail41.Tree.off
#check Tail41.Tree.on
#print axioms Tail41.Tree.on
#check Tail41.Tree.box
#print axioms Tail41.Tree.box
#check Tail41.Tree.mem_box
#print axioms Tail41.Tree.mem_box
#check Tail41.Tree.mem_independent
#print axioms Tail41.Tree.mem_independent
#check Tail41.Tree.mem_off
#print axioms Tail41.Tree.mem_off
#check Tail41.Tree.mem_on
#print axioms Tail41.Tree.mem_on
#check Tail41.Tree.family_ext
#print axioms Tail41.Tree.family_ext
#check Tail41.Tree.off_graft
#print axioms Tail41.Tree.off_graft
#check Tail41.Tree.on_graft
#print axioms Tail41.Tree.on_graft
#check Tail41.Tree.decompose
#print axioms Tail41.Tree.decompose
#check Tail41.Tree.off_disjoint_on
#print axioms Tail41.Tree.off_disjoint_on

-- Matching
#check Tail41.Tree.Paired
#print axioms Tail41.Tree.Paired
#check Tail41.Tree.OpenRoot
#print axioms Tail41.Tree.OpenRoot
#check Tail41.Tree.Paired.subgraph
#print axioms Tail41.Tree.Paired.subgraph
#check Tail41.Tree.Paired.perfect
#print axioms Tail41.Tree.Paired.perfect
#check Tail41.Tree.dotOpen
#print axioms Tail41.Tree.dotOpen
#check Tail41.Tree.OpenRoot.attach
#print axioms Tail41.Tree.OpenRoot.attach
#check Tail41.Tree.mate
#print axioms Tail41.Tree.mate
#check Tail41.Tree.OpenRoot.ne_root
#print axioms Tail41.Tree.OpenRoot.ne_root
#check Tail41.Tree.mate_inv
#print axioms Tail41.Tree.mate_inv
#check Tail41.Tree.mate_edge
#print axioms Tail41.Tree.mate_edge
#check Tail41.Tree.OpenRoot.close
#print axioms Tail41.Tree.OpenRoot.close
#check Tail41.Tree.star
#print axioms Tail41.Tree.star
#check Tail41.Tree.starOpen
#print axioms Tail41.Tree.starOpen
#check Tail41.Tree.outer
#print axioms Tail41.Tree.outer
#check Tail41.Tree.arm
#print axioms Tail41.Tree.arm
#check Tail41.Tree.sides
#print axioms Tail41.Tree.sides
#check Tail41.Tree.family
#print axioms Tail41.Tree.family
#check Tail41.Tree.armPaired
#print axioms Tail41.Tree.armPaired
#check Tail41.Tree.familyPaired
#print axioms Tail41.Tree.familyPaired
#check Tail41.Tree.star_size
#print axioms Tail41.Tree.star_size
#check Tail41.Tree.family_size
#print axioms Tail41.Tree.family_size
#check Tail41.Tree.family_matching
#print axioms Tail41.Tree.family_matching

-- Counting
#check Tail41.sizePoly
#print axioms Tail41.sizePoly
#check Tail41.sizePoly_coeff
#print axioms Tail41.sizePoly_coeff
#check Tail41.Tree.sizePoly_box
#print axioms Tail41.Tree.sizePoly_box
#check Tail41.Tree.without
#print axioms Tail41.Tree.without
#check Tail41.Tree.withRoot
#print axioms Tail41.Tree.withRoot
#check Tail41.Tree.total
#print axioms Tail41.Tree.total
#check Tail41.Tree.total_eq
#print axioms Tail41.Tree.total_eq
#check Tail41.Tree.without_graft
#print axioms Tail41.Tree.without_graft
#check Tail41.Tree.withRoot_graft
#print axioms Tail41.Tree.withRoot_graft
#check Tail41.Tree.indep_dot
#print axioms Tail41.Tree.indep_dot
#check Tail41.Tree.off_dot
#print axioms Tail41.Tree.off_dot
#check Tail41.Tree.on_dot
#print axioms Tail41.Tree.on_dot
#check Tail41.Tree.without_dot
#print axioms Tail41.Tree.without_dot
#check Tail41.Tree.withRoot_dot
#print axioms Tail41.Tree.withRoot_dot
#check Tail41.Mirror
#print axioms Tail41.Mirror
#check Tail41.Mirror.add
#print axioms Tail41.Mirror.add
#check Tail41.Mirror.mul
#print axioms Tail41.Mirror.mul
#check Tail41.Mirror.one
#print axioms Tail41.Mirror.one
#check Tail41.Mirror.freeSlot
#print axioms Tail41.Mirror.freeSlot
#check Tail41.Mirror.selected
#print axioms Tail41.Mirror.selected
#check Tail41.Mirror.raise
#print axioms Tail41.Mirror.raise
#check Tail41.Mirror.read
#print axioms Tail41.Mirror.read

-- Profiles
#check Tail41.Exposed
#print axioms Tail41.Exposed
#check Tail41.Closed
#print axioms Tail41.Closed
#check Tail41.Closed.total
#print axioms Tail41.Closed.total
#check Tail41.Exposed.total
#print axioms Tail41.Exposed.total
#check Tail41.Exposed.attach
#print axioms Tail41.Exposed.attach
#check Tail41.Exposed.close
#print axioms Tail41.Exposed.close
#check Tail41.dot_profile
#print axioms Tail41.dot_profile
#check Tail41.P
#print axioms Tail41.P
#check Tail41.Q
#print axioms Tail41.Q
#check Tail41.edge_profile
#print axioms Tail41.edge_profile
#check Tail41.star_profile
#print axioms Tail41.star_profile
#check Tail41.W
#print axioms Tail41.W
#check Tail41.Woff
#print axioms Tail41.Woff
#check Tail41.Z
#print axioms Tail41.Z
#check Tail41.H
#print axioms Tail41.H
#check Tail41.outer_profile
#print axioms Tail41.outer_profile
#check Tail41.middle_profile
#print axioms Tail41.middle_profile
#check Tail41.arm_profile
#print axioms Tail41.arm_profile
#check Tail41.sides_profile
#print axioms Tail41.sides_profile
#check Tail41.central
#print axioms Tail41.central
#check Tail41.central_mirror
#print axioms Tail41.central_mirror
#check Tail41.central_coeff
#print axioms Tail41.central_coeff

-- Triple
#check Tail41.Triple
#print axioms Tail41.Triple
#check Tail41.Triple.plus
#print axioms Tail41.Triple.plus
#check Tail41.Triple.mul
#print axioms Tail41.Triple.mul
#check Tail41.Triple.shift
#print axioms Tail41.Triple.shift
#check Tail41.Triple.block
#print axioms Tail41.Triple.block
#check Tail41.Triple.tip
#print axioms Tail41.Triple.tip
#check Tail41.Triple.tip_add
#print axioms Tail41.Triple.tip_add
#check Tail41.Triple.tip_mul
#print axioms Tail41.Triple.tip_mul
#check Tail41.Triple.tip_shift
#print axioms Tail41.Triple.tip_shift
#check Tail41.Triple.tip_block
#print axioms Tail41.Triple.tip_block
#check Tail41.Triple.free
#print axioms Tail41.Triple.free
#check Tail41.Triple.forced
#print axioms Tail41.Triple.forced
#check Tail41.Triple.tip_P
#print axioms Tail41.Triple.tip_P
#check Tail41.Triple.tip_Q
#print axioms Tail41.Triple.tip_Q
#check Tail41.Triple.tip_Q_one
#print axioms Tail41.Triple.tip_Q_one
#check Tail41.Triple.outside
#print axioms Tail41.Triple.outside
#check Tail41.Triple.barred
#print axioms Tail41.Triple.barred
#check Tail41.Triple.branch
#print axioms Tail41.Triple.branch
#check Tail41.Triple.joint
#print axioms Tail41.Triple.joint
#check Tail41.Triple.value
#print axioms Tail41.Triple.value
#check Tail41.Triple.tip_outside
#print axioms Tail41.Triple.tip_outside
#check Tail41.Triple.tip_barred
#print axioms Tail41.Triple.tip_barred
#check Tail41.Triple.tip_branch
#print axioms Tail41.Triple.tip_branch
#check Tail41.Triple.tip_value
#print axioms Tail41.Triple.tip_value
#check Tail41.Triple.block_hi
#print axioms Tail41.Triple.block_hi
#check Tail41.Triple.block_mid
#print axioms Tail41.Triple.block_mid
#check Tail41.Triple.free_hi
#print axioms Tail41.Triple.free_hi
#check Tail41.Triple.free_mid
#print axioms Tail41.Triple.free_mid
#check Tail41.Triple.forced_hi
#print axioms Tail41.Triple.forced_hi
#check Tail41.Triple.forced_mid
#print axioms Tail41.Triple.forced_mid
#check Tail41.tree_coefficients
#print axioms Tail41.tree_coefficients

-- Period
#check Tail41.left
#print axioms Tail41.left
#check Tail41.right
#print axioms Tail41.right
#check Tail41.counts
#print axioms Tail41.counts
#check Tail41.Breaks
#print axioms Tail41.Breaks
#check Tail41.size_formula
#print axioms Tail41.size_formula
#check Tail41.split_order
#print axioms Tail41.split_order
#check Tail41.base0
#print axioms Tail41.base0
#check Tail41.base1
#print axioms Tail41.base1
#check Tail41.base2
#print axioms Tail41.base2
#check Tail41.base3
#print axioms Tail41.base3
#check Tail41.base4
#print axioms Tail41.base4
#check Tail41.base5
#print axioms Tail41.base5
#check Tail41.base6
#print axioms Tail41.base6
#check Tail41.front
#print axioms Tail41.front
#check Tail41.first_tail
#print axioms Tail41.first_tail

-- Arm
#check Tail41.outside_hi
#print axioms Tail41.outside_hi
#check Tail41.outside_mid
#print axioms Tail41.outside_mid
#check Tail41.barred_hi
#print axioms Tail41.barred_hi
#check Tail41.barred_mid
#print axioms Tail41.barred_mid
#check Tail41.branch_hi
#print axioms Tail41.branch_hi
#check Tail41.branch_mid
#print axioms Tail41.branch_mid
#check Tail41.twice_mid
#print axioms Tail41.twice_mid
#check Tail41.barred_lower
#print axioms Tail41.barred_lower
#check Tail41.scale_lower
#print axioms Tail41.scale_lower
#check Tail41.far_lower
#print axioms Tail41.far_lower
#check Tail41.mid_estimate
#print axioms Tail41.mid_estimate
#check Tail41.hi_estimate
#print axioms Tail41.hi_estimate
#check Tail41.ArmBounds
#print axioms Tail41.ArmBounds
#check Tail41.arm_bounds
#print axioms Tail41.arm_bounds

-- Center
#check Tail41.center_hi
#print axioms Tail41.center_hi
#check Tail41.center_mid
#print axioms Tail41.center_mid
#check Tail41.joint_lo
#print axioms Tail41.joint_lo
#check Tail41.center_lo
#print axioms Tail41.center_lo
#check Tail41.main_mid
#print axioms Tail41.main_mid
#check Tail41.side_mid
#print axioms Tail41.side_mid
#check Tail41.middle_bound
#print axioms Tail41.middle_bound
#check Tail41.margin
#print axioms Tail41.margin
#check Tail41.uniform_break
#print axioms Tail41.uniform_break
#check Tail41.tail
#print axioms Tail41.tail
#check Tail41.all_scales
#print axioms Tail41.all_scales

-- Main
#check Tail41.witness_of_value
#print axioms Tail41.witness_of_value
#check Tail41.exampleTree
#print axioms Tail41.exampleTree
#check Tail41.exampleTree_spec
#print axioms Tail41.exampleTree_spec
#check Tail41.all_orders
#print axioms Tail41.all_orders
#check Tail41.all_orders_explicit
#print axioms Tail41.all_orders_explicit

#print Tail41.Target
#print Tail41.Witness
#print Tail41.a
#print Tail41.independent
#print Tail41.exampleTree
