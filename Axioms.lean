import UEF
import UEFReal
import UEFRoots
import UEFTime
import UEFBell
import UEFFields
import UEFGauss
import UEFEmergence
import UEFStandardModel
import UEFGolden
import UEFDark
import UEFGravity
import UEFHolography
import UEFTorus
import UEFTunneling
import UEFContainment
import UEFMoral
import UEFCycle
import UEFCollapse
import UEFBridges
import UEFRiemann
import UEFComplexity
import UEFFluids
import UEFGauge
import UEFElliptic
import UEFHodge
import UEFPoincare
import UEFErdos
import UEFPredictions
import UEFReciprocity
import UEFGlobal
import UEFChannels
import UEFStone
import UEFCh24
import UEFCh25
import UEFCh26
import UEFCh27
import UEFCh28
import UEFCh29
import UEFCh30
import UEFCh31

#print axioms UEF.the_one_equation
#print axioms UEF.Reals.transport
#print axioms UEF.Reals.proposition_8_6
#print axioms UEF.Reals.inv_phi
#print axioms UEF.Reals.kk_mode
#print axioms UEF.Reals.fibre_integral
#print axioms UEF.Roots.roots
#print axioms UEF.Roots.A1_9_every_ray
#print axioms UEF.Roots.A1_9
#print axioms UEF.Roots.thesis
#print axioms UEF.Roots.contradiction_is_absence
#print axioms UEF.Roots.N4
#print axioms UEF.Roots.E35_noether
#print axioms UEF.Roots.not_random_of_computable
#print axioms UEF.Roots.N9
#print axioms UEF.Roots.N10
#print axioms UEF.Roots.lemma2
#print axioms UEF.Roots.spread
#print axioms UEF.Roots.lemma4
#print axioms UEF.Roots.conservation
#print axioms UEF.Roots.no_computable_is_random
#print axioms UEF.Roots.seeded_repeats
#print axioms UEF.Time.theorem6
#print axioms UEF.Time.time_requires_events
#print axioms UEF.Bell.chsh
#print axioms UEF.Bell.quantum_S
#print axioms UEF.Bell.no_predetermined_strategy
#print axioms UEF.Fields.positive_definite
#print axioms UEF.Fields.no_split
#print axioms UEF.Gauss.E32
#print axioms UEF.Gauss.A4
#print axioms UEF.Gauss.phase_invariant
#print axioms UEF.Gauss.charge_conserved
#print axioms UEF.Emergence.record_grows
#print axioms UEF.Emergence.labels_preserve_order
#print axioms UEF.StandardModel.quadratic_negative
#print axioms UEF.StandardModel.vacuum_is_minimum
#print axioms UEF.StandardModel.higgs_mass
#print axioms UEF.StandardModel.lambda_value
#print axioms UEF.StandardModel.asymptotic_freedom
#print axioms UEF.StandardModel.mass_ratio
#print axioms UEF.StandardModel.tan_sq_value
#print axioms UEF.StandardModel.weyl_count
#print axioms UEF.Golden.binary_partition
#print axioms UEF.Golden.whole
#print axioms UEF.Golden.theorem19
#print axioms UEF.Golden.invPhi_self_similar
#print axioms UEF.Dark.partition
#print axioms UEF.Dark.dark_measure_pos
#print axioms UEF.Dark.tan_unbounded
#print axioms UEF.Dark.photon_vanishes
#print axioms UEF.Dark.fieldStrength_zero
#print axioms UEF.Dark.holonomy_zero
#print axioms UEF.Dark.no_dark_no_photon
#print axioms UEF.Dark.photon_needs_dark
#print axioms UEF.Dark.no_gauge_coupling
#print axioms UEF.Dark.no_gauge_coupling_integral
#print axioms UEF.Dark.dark_momentum
#print axioms UEF.Dark.p_dark_zero
#print axioms UEF.Dark.w_dark_zero
#print axioms UEF.Dark.eta_planck
#print axioms UEF.Dark.units_forced
#print axioms UEF.Gravity.horizon_entropy
#print axioms UEF.Gravity.horizon_correction_iff
#print axioms UEF.Gravity.tortoise
#print axioms UEF.Gravity.ingoing_form
#print axioms UEF.Gravity.ingoing_det
#print axioms UEF.Gravity.ingoing_smooth
#print axioms UEF.Gravity.infall_crosses
#print axioms UEF.Gravity.infall_time
#print axioms UEF.Gravity.planck_energy
#print axioms UEF.Gravity.friedmann_acceleration
#print axioms UEF.Gravity.geodesic_equation
#print axioms UEF.Gravity.grr
#print axioms UEF.Gravity.flat_fixes_K
#print axioms UEF.Gravity.friedmann_second
#print axioms UEF.Holography.EF_zero_iff
#print axioms UEF.Holography.bridge_mass
#print axioms UEF.Holography.H_eq
#print axioms UEF.Torus.attack_detected
#print axioms UEF.Tunneling.closed_length
#print axioms UEF.Tunneling.radial_green
#print axioms UEF.Tunneling.Ccorr_one_iff
#print axioms UEF.Tunneling.lock_exists
#print axioms UEF.Containment.feasible_later
#print axioms UEF.Containment.contracts_to_ker
#print axioms UEF.Containment.gtc_strict
#print axioms UEF.Moral.energy_zero_iff
#print axioms UEF.Moral.free_energy_falls
#print axioms UEF.Cycle.tortoise
#print axioms UEF.Cycle.dust_conserved
#print axioms UEF.Cycle.winding_integer
#print axioms UEF.Collapse.minimizer_unique
#print axioms UEF.Collapse.identity_attractor
#print axioms UEF.Collapse.drift_log
#print axioms UEF.Collapse.laplace
#print axioms UEF.Collapse.coherence_one_iff
#print axioms UEF.Bridges.closure
#print axioms UEF.Bridges.constant_bridge
#print axioms UEF.Bridges.B5
#print axioms UEF.Riemann.transport_determinant
#print axioms UEF.Riemann.spectral_bridge
#print axioms UEF.Riemann.xi4_zero_iff
#print axioms UEF.Riemann.theorem_xi4_5
#print axioms UEF.Bridges.K7.certifiable_iff
#print axioms UEF.Bridges.invariant_tangent
#print axioms UEF.Bridges.cannot_stay
#print axioms UEF.Bridges.cannot_be_held
#print axioms UEF.Bridges.binary
#print axioms UEF.Bridges.one_opens_all
#print axioms UEF.Bridges.tests_spread
#print axioms UEF.Bridges.all_open_at_once
#print axioms UEF.Bridges.counterfactual_all
#print axioms UEF.Bridges.together
#print axioms UEF.Bridges.pinned_lock_iff
#print axioms UEF.Bridges.pinned_world
#print axioms UEF.Bridges.noether_defect
#print axioms UEF.Bridges.closed_loop_zero
#print axioms UEF.Bridges.xi_from_action
#print axioms UEF.Bridges.action_to_seven
#print axioms UEF.Bridges.ker_nonempty
#print axioms UEF.Bridges.joint_iff
#print axioms UEF.Bridges.noncontradiction_to_seven
#print axioms UEF.Bridges.binary_existence
#print axioms UEF.Bridges.constantly_zero
#print axioms UEF.Complexity.Θ_injective
#print axioms UEF.Complexity.threshold
#print axioms UEF.Fluids.enstrophy
#print axioms UEF.Gauge.decoupling
#print axioms UEF.Gauge.transverse_mass
#print axioms UEF.Elliptic.sha_finite
#print axioms UEF.Hodge.steps_9_10
#print axioms UEF.Poincare.volume_bound
#print axioms UEF.Erdos.power_law
#print axioms UEF.Erdos.isometries_of_Z
#print axioms UEF.Erdos.erdos_AP
#print axioms UEF.Erdos.green_tao
#print axioms UEF.Predictions.F10_jarlskog
#print axioms UEF.Reciprocity.one_theory
#print axioms UEF.Reciprocity.uef_doc_reciprocal
#print axioms UEF.Reciprocity.each_in_the_other
#print axioms UEF.Reciprocity.nothing_added
#print axioms UEF.Reciprocity.one_reciprocal
#print axioms UEF.Global.lemma5
#print axioms UEF.Global.unique_ground
#print axioms UEF.Global.one_open_does_not_certify
#print axioms UEF.Global.lemma_1_1
#print axioms UEF.Global.compose
#print axioms UEF.Global.prod_eq_exp_sum
#print axioms UEF.Global.global_closure
#print axioms UEF.Global.same_result
#print axioms UEF.Channels.projection_closure
#print axioms UEF.Channels.certificate
#print axioms UEF.Channels.counterfactual
#print axioms UEF.Channels.no_channel_alone
#print axioms UEF.Channels.not_ground
#print axioms UEF.Channels.refutation
#print axioms UEF.Channels.xi1_eq_zero_iff
#print axioms UEF.Channels.xi1_poly
#print axioms UEF.Channels.xi2_eq_zero_iff
#print axioms UEF.Channels.xi2_all_time
#print axioms UEF.Channels.xi3_eq_zero_iff
#print axioms UEF.Channels.gap_positive
#print axioms UEF.Channels.xi4_eq_zero_iff
#print axioms UEF.Channels.xi4_gamma
#print axioms UEF.Channels.xi5_ground
#print axioms UEF.Channels.xi6_eq_zero_iff
#print axioms UEF.Channels.xi7sum_eq_zero_iff
#print axioms UEF.Channels.xi7_end_state

-- UEFStone
#print axioms UEF.Stone.UnitaryGroup.norm_map
#print axioms UEF.Stone.UnitaryGroup.inv_left
#print axioms UEF.Stone.UnitaryGroup.surjective
#print axioms UEF.Stone.UnitaryGroup.inner_adj
#print axioms UEF.Stone.UnitaryGroup.comm
#print axioms UEF.Stone.UnitaryGroup.q_add
#print axioms UEF.Stone.UnitaryGroup.q_smul
#print axioms UEF.Stone.UnitaryGroup.tendsto_lim0
#print axioms UEF.Stone.UnitaryGroup.lim0_eq
#print axioms UEF.Stone.UnitaryGroup.lim0_add
#print axioms UEF.Stone.UnitaryGroup.lim0_smul
#print axioms UEF.Stone.UnitaryGroup.H_apply
#print axioms UEF.Stone.UnitaryGroup.I_smul_H
#print axioms UEF.Stone.UnitaryGroup.tendsto_q
#print axioms UEF.Stone.UnitaryGroup.hasDerivAt_orbit
#print axioms UEF.Stone.UnitaryGroup.U_mem_D
#print axioms UEF.Stone.UnitaryGroup.H_U
#print axioms UEF.Stone.UnitaryGroup.tendsto_neg_punctured
#print axioms UEF.Stone.UnitaryGroup.inner_q
#print axioms UEF.Stone.UnitaryGroup.symmetric
#print axioms UEF.Stone.UnitaryGroup.norm_integral_U_le
#print axioms UEF.Stone.UnitaryGroup.integral_U_sub
#print axioms UEF.Stone.UnitaryGroup.ftc
#print axioms UEF.Stone.UnitaryGroup.hasDerivAt_integral
#print axioms UEF.Stone.UnitaryGroup.mem_D_of_integral
#print axioms UEF.Stone.UnitaryGroup.H_isClosed
#print axioms UEF.Stone.UnitaryGroup.integrable_smul
#print axioms UEF.Stone.UnitaryGroup.U_smooth
#print axioms UEF.Stone.UnitaryGroup.smooth_mem_D
#print axioms UEF.Stone.UnitaryGroup.scaled_contDiff
#print axioms UEF.Stone.UnitaryGroup.scaled_hasCompactSupport
#print axioms UEF.Stone.UnitaryGroup.integral_scaled
#print axioms UEF.Stone.UnitaryGroup.integral_abs_scaled
#print axioms UEF.Stone.UnitaryGroup.smooth_approx
#print axioms UEF.Stone.UnitaryGroup.dense_D
#print axioms UEF.Stone.UnitaryGroup.adjoint_domain_le
#print axioms UEF.Stone.UnitaryGroup.H_selfAdjoint
#print axioms UEF.Stone.UnitaryGroup.inner_H_real
#print axioms UEF.Stone.UnitaryGroup.im_bound
#print axioms UEF.Stone.UnitaryGroup.resolvent_of_im_ne
#print axioms UEF.Stone.UnitaryGroup.spectrum_real
#print axioms UEF.Stone.UnitaryGroup.generates_H
#print axioms UEF.Stone.UnitaryGroup.group_unique
#print axioms UEF.Stone.UnitaryGroup.H_unique
#print axioms UEF.Stone.UnitaryGroup.stone

-- UEFCh24
#print axioms UEF.Ch24.chapters_in_turn
#print axioms UEF.Ch24.test1_propagates
#print axioms UEF.Ch24.test2_propagates
#print axioms UEF.Ch24.test3_propagates
#print axioms UEF.Ch24.test4_propagates
#print axioms UEF.Ch24.test5_propagates
#print axioms UEF.Ch24.test6_propagates
#print axioms UEF.Ch24.test7_propagates
#print axioms UEF.Ch24.violate_one_violates_all
#print axioms UEF.Ch24.test1
#print axioms UEF.Ch24.test2_no_gap
#print axioms UEF.Ch24.test2_decoupling
#print axioms UEF.Ch24.test2
#print axioms UEF.Ch24.test3
#print axioms UEF.Ch24.test4
#print axioms UEF.Ch24.test5
#print axioms UEF.Ch24.test6
#print axioms UEF.Ch24.test7
#print axioms UEF.Ch24.tests
#print axioms UEF.Ch24.solve_iff_all
#print axioms UEF.Ch24.CF_steps_1_2
#print axioms UEF.Ch24.CF_step_3
#print axioms UEF.Ch24.CF_step_4
#print axioms UEF.Ch24.CF_step_5_product
#print axioms UEF.Ch24.CF_step_5_defect
#print axioms UEF.Ch24.CF_step_5_VK
#print axioms UEF.Ch24.remark_CF
#print axioms UEF.Ch24.corollary_CF1
#print axioms UEF.Ch24.complete_projection_closure
#print axioms UEF.Ch24.B1_i
#print axioms UEF.Ch24.B1_ii
#print axioms UEF.Ch24.B1_iii
#print axioms UEF.Ch24.B2
#print axioms UEF.Ch24.B3
#print axioms UEF.Ch24.B3_serrin
#print axioms UEF.Ch24.B4
#print axioms UEF.Ch24.B5_linear
#print axioms UEF.Ch24.B5
#print axioms UEF.Ch24.B6
#print axioms UEF.Ch24.B7_einstein
#print axioms UEF.Ch24.B7
#print axioms UEF.Ch24.bridge_step
#print axioms UEF.Ch24.theorem_24_1
#print axioms UEF.Ch24.theorem_24_1_item5

-- UEFCh25
#print axioms UEF.Ch25.statement_instance
#print axioms UEF.Ch25.P_sub_NP
#print axioms UEF.Ch25.P_eq_NP_of
#print axioms UEF.Ch25.padded_time
#print axioms UEF.Ch25.rows
#print axioms UEF.Ch25.k_eq
#print axioms UEF.Ch25.δI_spec
#print axioms UEF.Ch25.injectivity_step1
#print axioms UEF.Ch25.injectivity_step2
#print axioms UEF.Ch25.lemma_xi1_0'
#print axioms UEF.Ch25.step_correspondence_step1
#print axioms UEF.Ch25.delta_ne_zero
#print axioms UEF.Ch25.σ_injective
#print axioms UEF.Ch25.step_correspondence_step3
#print axioms UEF.Ch25.step_correspondence_step4
#print axioms UEF.Ch25.time_strictMono
#print axioms UEF.Ch25.lemma_xi1_1
#print axioms UEF.Ch25.corollary_xi1_1_1
#print axioms UEF.Ch25.canonicity_step1
#print axioms UEF.Ch25.canonicity_step2
#print axioms UEF.Ch25.energy
#print axioms UEF.Ch25.vertex_mesh
#print axioms UEF.Ch25.hypercube_card
#print axioms UEF.Ch25.lemma_xi1_0
#print axioms UEF.Ch25.diameter
#print axioms UEF.Ch25.lemma_xi1_2_a
#print axioms UEF.Ch25.lemma_xi1_2_step3
#print axioms UEF.Ch25.lemma_xi1_2_c
#print axioms UEF.Ch25.two_witnesses
#print axioms UEF.Ch25.quadratic_growth_step2
#print axioms UEF.Ch25.quadratic_growth_step1
#print axioms UEF.Ch25.quadratic_growth_step3
#print axioms UEF.Ch25.quadratic_growth_reach
#print axioms UEF.Ch25.lemma_xi1_2'
#print axioms UEF.Ch25.descent_lemma
#print axioms UEF.Ch25.theorem_xi1_3_step2
#print axioms UEF.Ch25.theorem_xi1_3_step3
#print axioms UEF.Ch25.theorem_xi1_3_step4
#print axioms UEF.Ch25.theorem_xi1_3_step5
#print axioms UEF.Ch25.theorem_xi1_3_step6
#print axioms UEF.Ch25.theorem_xi1_3_step7
#print axioms UEF.Ch25.theorem_xi1_3_step7_round
#print axioms UEF.Ch25.theorem_xi1_3_step8
#print axioms UEF.Ch25.theorem_xi1_3
#print axioms UEF.Ch25.theorem_xi1_4_runtime
#print axioms UEF.Ch25.theorem_xi1_4
#print axioms UEF.Ch25.P_eq_NP_under_M
#print axioms UEF.Ch25.embedding_chain
#print axioms UEF.Ch25.item_1_2
#print axioms UEF.Ch25.item_3_4
#print axioms UEF.Ch25.item_8
#print axioms UEF.Ch25.item_9

-- UEFCh26
#print axioms UEF.Ch26.transport_pointwise
#print axioms UEF.Ch26.pd_normSq
#print axioms UEF.Ch26.ibp_div
#print axioms UEF.Ch26.transport_vanishes
#print axioms UEF.Ch26.ibp_lapl
#print axioms UEF.Ch26.holder3
#print axioms UEF.Ch26.energy_linear
#print axioms UEF.Ch26.pd_mul
#print axioms UEF.Ch26.commutator
#print axioms UEF.Ch26.gronwall_grad
#print axioms UEF.Ch26.H1_bound
#print axioms UEF.Ch26.step3_constants
#print axioms UEF.Ch26.continuity_channel
#print axioms UEF.Ch26.vorticity_jet
#print axioms UEF.Ch26.curl_grad
#print axioms UEF.Ch26.curl_SgradS_jet
#print axioms UEF.Ch26.Ccurl_bound
#print axioms UEF.Ch26.back_reaction
#print axioms UEF.Ch26.enstrophy_step5
#print axioms UEF.Ch26.sqrt_le_half
#print axioms UEF.Ch26.enstrophy_gronwall
#print axioms UEF.Ch26.grad_curl_jet
#print axioms UEF.Ch26.sobolev_R3
#print axioms UEF.Ch26.serrin
#print axioms UEF.Ch26.global_regularity

-- UEFCh27
#print axioms UEF.Ch27.sgn_mul_sgn_one
#print axioms UEF.Ch27.sgn_mul_sgn_three
#print axioms UEF.Ch27.sgn_mul_sgn_two
#print axioms UEF.Ch27.sgn_sq
#print axioms UEF.Ch27.star_star_apply
#print axioms UEF.Ch27.star_star_one
#print axioms UEF.Ch27.star_star_three
#print axioms UEF.Ch27.star_star_two
#print axioms UEF.Ch27.star_isometry
#print axioms UEF.Ch27.ip_symm
#print axioms UEF.Ch27.star_comm_lapl
#print axioms UEF.Ch27.step2
#print axioms UEF.Ch27.gauge_invariant
#print axioms UEF.Ch27.step4
#print axioms UEF.Ch27.step8
#print axioms UEF.Ch27.complete_square
#print axioms UEF.Ch27.step7
#print axioms UEF.Ch27.step9_curl
#print axioms UEF.Ch27.step9_transverse
#print axioms UEF.Ch27.step10
#print axioms UEF.Ch27.mass_pos
#print axioms UEF.Ch27.step11
#print axioms UEF.Ch27.step12_constant
#print axioms UEF.Ch27.step12_decay
#print axioms UEF.Ch27.steps14_15

-- UEFCh28
#print axioms UEF.Ch28.lemma_1_1
#print axioms UEF.Ch28.step1
#print axioms UEF.Ch28.step2
#print axioms UEF.Ch28.step3
#print axioms UEF.Ch28.index_eq_natAbs_det
#print axioms UEF.Ch28.snf_factor
#print axioms UEF.Ch28.step1_weight
#print axioms UEF.Ch28.step3_full
#print axioms UEF.Ch28.step5
#print axioms UEF.Ch28.definition_2
#print axioms UEF.Ch28.K_zero
#print axioms UEF.Ch28.K_even
#print axioms UEF.Ch28.laplace_cos
#print axioms UEF.Ch28.fourier_K
#print axioms UEF.Ch28.mass
#print axioms UEF.Ch28.gram_eq_normSq
#print axioms UEF.Ch28.reproducing_bound
#print axioms UEF.Ch28.translate
#print axioms UEF.Ch28.translate_inner
#print axioms UEF.Ch28.translate_group
#print axioms UEF.Ch28.strong_continuity_kernel
#print axioms UEF.Ch28.strong_continuity_limit
#print axioms UEF.Ch28.strong_continuity_extend
#print axioms UEF.Ch28.step3_stone
#print axioms UEF.Ch28.theorem_xi4_4_1
#print axioms UEF.Ch28.continuation
#print axioms UEF.Ch28.ζc_eq
#print axioms UEF.Ch28.ζc_entire_symm
#print axioms UEF.Ch28.ζc_zero_one
#print axioms UEF.Ch28.test_function
#print axioms UEF.Ch28.fold
#print axioms UEF.Ch28.pole_bracket
#print axioms UEF.Ch28.bridge_step3
#print axioms UEF.Ch28.unitarity_line
#print axioms UEF.Ch28.theorem_xi4_5_spectral
#print axioms UEF.Ch28.theorem_xi4_5

-- UEFCh29
#print axioms UEF.Ch29.step3
#print axioms UEF.Ch29.step5
#print axioms UEF.Ch29.step6
#print axioms UEF.Ch29.step7
#print axioms UEF.Ch29.step8_torsion
#print axioms UEF.Ch29.step8_free
#print axioms UEF.Ch29.step9_torsion
#print axioms UEF.Ch29.step9_finitely_many
#print axioms UEF.Ch29.step9_collapse
#print axioms UEF.Ch29.step9_rank
#print axioms UEF.Ch29.step10

-- UEFCh30
#print axioms UEF.Ch30.step3
#print axioms UEF.Ch30.step4_complement
#print axioms UEF.Ch30.step4_split
#print axioms UEF.Ch30.step4_equiv
#print axioms UEF.Ch30.step9
#print axioms UEF.Ch30.step10
#print axioms UEF.Ch30.step5
#print axioms UEF.Ch30.step5_unimodular

-- UEFCh31
#print axioms UEF.Ch31.channel_forms
#print axioms UEF.Ch31.ric_bound
#print axioms UEF.Ch31.scalar_evolution
#print axioms UEF.Ch31.min_nondecreasing
#print axioms UEF.Ch31.collapse_argmin
#print axioms UEF.Ch31.volume_bound
#print axioms UEF.Ch31.surgery_count
#print axioms UEF.Ch31.end_state
#print axioms UEF.Ch31.reassembly
