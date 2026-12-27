import Common
import Halpern
import PCRM
import ecCRM

/-!
# Axiom Audit for `lean-formalizations`

Run with:
```sh
lake env lean scripts/verify_axioms.lean
```
Every declaration printed below must depend solely on standard Lean axioms
(`[propext, Classical.choice, Quot.sound]`).
-/

-- Shared geometry & Fejér foundations (`Common`)
#print axioms Common.metricProj_pythag
#print axioms Common.metricProj_convex_comb_eq
#print axioms Common.metricProj_affine_inner_eq_zero_iff
#print axioms Common.metricProj_affine_pythag
#print axioms Common.reflector_affine_norm_sub_eq
#print axioms Common.metricProj_affine_combo
#print axioms Common.reflector_affine_combo
#print axioms Common.metricProj_inter_of_affine
#print axioms Common.affine_inter_error_bound
#print axioms Common.pcrmOp_eq_proj_halfspaces
#print axioms Common.slater_localErrorBound
#print axioms Common.IsFejerMonotone.tendsto_of_tendsto_maxGap
#print axioms Common.IsFejerMonotone.norm_sub_le_two_infDist
#print axioms Common.IsFejerMonotone.rlinear_of_qlinear_dist
#print axioms Common.IsFejerMonotone.superlinear_of_superlinear_dist

-- Halpern iterations under Hölder error bounds (`Halpern`)
#print axioms Halpern.fixedPoints_eq_interSet
#print axioms Halpern.holder_eb_contraction
#print axioms Halpern.order_recursion
#print axioms Halpern.order_recursion_tight
#print axioms Halpern.tendsto_zero_of_subseq_implication
#print axioms Halpern.halpernSeq_tendsto_metricProj
#print axioms Halpern.halpernIter_tendsto_metricProj
#print axioms Halpern.halpernSeq_dist_rate
#print axioms Halpern.halpernSeq_norm_rate
#print axioms Halpern.halpernSeq_norm_rate_linear
#print axioms Halpern.halpernSeq_harmonic_complexity
#print axioms Halpern.harmonicAsympFactor_min
#print axioms Halpern.mapOp_localDecrease
#print axioms Halpern.cimminoOp_localDecrease
#print axioms Halpern.threePMOp_localDecrease
#print axioms Halpern.a3pm_localDecrease
#print axioms Halpern.sccrmOp_localDecrease
#print axioms Halpern.crmOp_localDecreaseOn
#print axioms Halpern.halpernMAP_norm_isBigO
#print axioms Halpern.halpernCimmino_norm_isBigO
#print axioms Halpern.halpernThreePM_norm_isBigO
#print axioms Halpern.halpernA3PM_norm_isBigO
#print axioms Halpern.halpernSCCRM_norm_isBigO
#print axioms Halpern.halpernCRM_norm_isBigO

-- Parallelizing the Circumcentered-Reflection Method (`PCRM`)
#print axioms PCRM.metricProj_inter_of_mem_reflectAffineHull
#print axioms PCRM.fspmOp_mem_reflectAffineHull
#print axioms PCRM.metricProj_fspmOp_iterate
#print axioms PCRM.fspmOp_one_step_contraction
#print axioms PCRM.fspmOp_linear_convergence
#print axioms PCRM.contractionFactor_fspmOp_lt_one
#print axioms PCRM.isCircumcenterFin_iff_gram_system
#print axioms PCRM.metricProj_reflectAffineHull_isCircumcenterFin
#print axioms PCRM.pcrmAffOp_eq_metricProj_reflectAffineHull
#print axioms PCRM.pcrmAffOp_mem_inter_of_hyperplanes
#print axioms PCRM.pcrmAffOp_pythag_of_mem_reflectAffineHull
#print axioms PCRM.metricProj_pcrmAffOp_iterate
#print axioms PCRM.pcrmAffOp_norm_sq_sub_eq
#print axioms PCRM.pcrmAffOp_dist_sq_add_dist_sq_le
#print axioms PCRM.pcrmAffOp_localDecrease
#print axioms PCRM.pcrmAffOp_one_step_contraction
#print axioms PCRM.pcrmAffOp_linear_convergence
#print axioms PCRM.pcrmAffOp_le_fspmOp_pointwise
#print axioms PCRM.contractionFactor_pcrmAffOp_le_fspmOp
#print axioms PCRM.contractionFactor_pcrmAffOp_le_iInf_fspmOp

-- Deep Centralization for the Circumcentered Reflection Method (`ecCRM`)
#print axioms ecCRM.centralized_interp
#print axioms ecCRM.pcrmOp_decrease_maxGap
#print axioms ecCRM.ecCRM_global_convergence
#print axioms ecCRM.pcrm_linear_advance
#print axioms ecCRM.ecCRM_single_step_rate
#print axioms ecCRM.ecCRM_linear_convergence
#print axioms ecCRM.ecCRM_deep_kernel_rates
#print axioms ecCRM.c1_tangency_uniform
#print axioms ecCRM.c1_tangency_limit
#print axioms ecCRM.supporting_eq_tangent_near
#print axioms ecCRM.pcrm_superlinear_uniform
#print axioms ecCRM.pcrm_superlinear_seq
#print axioms ecCRM.ecCRM_superlinear_of_range_subset
#print axioms ecCRM.ecCRM_superlinear_of_vanishing_alpha
