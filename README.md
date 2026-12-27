# Lean 4 Formalizations of Projection and Circumcenter Methods

[![Lean 4 CI](https://github.com/pabl0ck/lean-formalizations/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/pabl0ck/lean-formalizations/actions/workflows/lean_action_ci.yml)

Machine-checked [Lean 4](https://lean-lang.org/) (`v4.37.0`) + [Mathlib](https://github.com/leanprover-community/mathlib4) formalizations of research papers on convex feasibility, best approximation, Halpern iterations, and circumcentered reflection methods by [Pablo Barros](https://pabl0ck.github.io) and collaborators.

All proofs are complete: **zero `sorry`s**, **zero `admit`s**, and **zero custom axioms** — every theorem depends exclusively on Lean's standard axioms (`[propext, Classical.choice, Quot.sound]`). All cited auxiliary results (segment invariance of metric projections, global affine error bounds, Slater interiority $\Rightarrow$ local error bounds, centralized PCRM halfspace/hyperplane projections, Fejér rate transfers, and $C^1$ manifold tangency estimates) are proved from first principles.

---

## Formalized Papers

### 1. Halpern Iterations under Hölder Error Bounds (`Halpern/`)
**Paper:** P. Barros, V. Guigues, R. Behling, and L.-R. Santos, *New operator designs for Halpern iterations with explicit rates under Hölder error bounds*, Mathematics of Computation, [doi:10.1090/mcom/4267](https://doi.org/10.1090/mcom/4267) · [Explainer](https://pabl0ck.github.io/research.html#halpern)

| Paper Result | Lean Declaration | File |
| --- | --- | --- |
| Lemma 2.1, Lemma 2.6, Lemma 2.8 | `tendsto_distToInter_of_bounded_of_maxViolation`, `fixedPoints_eq_interSet`, `holder_eb_contraction` | [`Halpern/Halpern/Preliminaries.lean`](Halpern/Halpern/Preliminaries.lean) |
| Lemmas 2.11–2.13, Remark 2.14, Lemma 3.1 | `sum_tendsto_atTop`, `limit_contraction`, `order_recursion`, `order_recursion_tight`, `tendsto_zero_of_subseq_implication` | [`Halpern/Halpern/Sequences.lean`](Halpern/Halpern/Sequences.lean) |
| Theorem 3.2 (strong convergence to $P_S(x_0)$) | `halpernSeq_tendsto_metricProj`, `halpernIter_tendsto_metricProj` | [`Halpern/Halpern/Convergence.lean`](Halpern/Halpern/Convergence.lean) |
| Theorems 3.3 & 3.4 (explicit Hölder rates) | `halpernSeq_dist_rate`, `halpernSeq_norm_rate`, `halpernIter_norm_isBigO_of_holderRegular` | [`Halpern/Halpern/Convergence.lean`](Halpern/Halpern/Convergence.lean) |
| Corollaries 3.5–3.6, Remark 3.7 | `halpernSeq_norm_rate_linear`, `halpernSeq_harmonic_complexity`, `harmonicAsympFactor_min` | [`Halpern/Halpern/Convergence.lean`](Halpern/Halpern/Convergence.lean) |
| Section 4.1–4.6 (MAP, Cimmino, 3PM, A3PM, SCCRM, CRM) | `mapOp_localDecrease`, `cimminoOp_localDecrease`, `threePMOp_localDecrease`, `a3pm_localDecrease`, `sccrmOp_localDecrease`, `crmOp_localDecreaseOn` (+ Halpern rates) | [`Halpern/Halpern/Operators/`](Halpern/Halpern/Operators) |

---

### 2. Parallelizing the Circumcentered-Reflection Method (`PCRM/`)
**Paper:** P. Barros, R. Behling, V. Guigues, and L.-R. Santos, *Parallelizing the circumcentered reflection method*, [arXiv:2505.17258](https://arxiv.org/abs/2505.17258) · [Explainer](https://pabl0ck.github.io/research.html#pcrm)

| Paper Result | Lean Declaration | File |
| --- | --- | --- |
| Prop. 2, Lemma 3, Prop. 4 (affine projections & Hoffman error bound) | `metricProj_affine_*`, `reflector_affine_*`, `metricProj_inter_of_affine`, `affine_inter_error_bound` | [`Common/Affine.lean`](Common/Affine.lean) |
| Lemmas 5–6 (affine hull invariance & F-SPM) | `metricProj_inter_of_mem_reflectAffineHull`, `fspmOp_mem_reflectAffineHull`, `metricProj_fspmOp_iterate` | [`PCRM/PCRM/FSPM.lean`](PCRM/PCRM/FSPM.lean) |
| Theorem 7 (linear convergence of F-SPM & $q_F < 1$) | `fspmOp_one_step_contraction`, `fspmOp_linear_convergence`, `contractionFactor_fspmOp_lt_one` | [`PCRM/PCRM/FSPM.lean`](PCRM/PCRM/FSPM.lean) |
| Section 3.1 (Gram linear system & 1-step hyperplane convergence) | `isCircumcenterFin_iff_gram_system`, `pcrmAffOp_mem_inter_of_hyperplanes` | [`PCRM/PCRM/PCRM.lean`](PCRM/PCRM/PCRM.lean) |
| Lemmas 8–12 (existence/uniqueness, Pythagoras, contraction) | `pcrmAffOp_eq_metricProj_reflectAffineHull`, `pcrmAffOp_pythag_of_mem_reflectAffineHull`, `metricProj_pcrmAffOp_iterate`, `pcrmAffOp_dist_sq_add_dist_sq_le`, `pcrmAffOp_one_step_contraction` | [`PCRM/PCRM/PCRM.lean`](PCRM/PCRM/PCRM.lean) |
| Theorem 13 (linear convergence of P-CRM) | `pcrmAffOp_linear_convergence` | [`PCRM/PCRM/PCRM.lean`](PCRM/PCRM/PCRM.lean) |
| Proposition 14 ($q_P \le \inf_p q_F(p) < 1$) | `pcrmAffOp_le_fspmOp_pointwise`, `contractionFactor_pcrmAffOp_le_fspmOp`, `contractionFactor_pcrmAffOp_le_iInf_fspmOp` | [`PCRM/PCRM/PCRM.lean`](PCRM/PCRM/PCRM.lean) |

---

### 3. Deep Centralization for the Circumcentered Reflection Method (`ecCRM/`)
**Paper:** P. Barros, *Deep centralization for the circumcentered reflection method*, [arXiv:2512.05324](https://arxiv.org/abs/2512.05324) · [Explainer](https://pabl0ck.github.io/research.html#deep-centralization)

| Paper Result | Lean Declaration | File |
| --- | --- | --- |
| Prop. 1 (Fejér convergence, R-linear & superlinear transfer) | `IsFejerMonotone.tendsto_of_tendsto_maxGap`, `norm_sub_le_two_infDist`, `rlinear_of_qlinear_dist`, `superlinear_of_superlinear_dist` | [`Common/Fejer.lean`](Common/Fejer.lean) |
| Lemma 2 & eq. (17) (centralized PCRM = halfspace/hyperplane projection) + Slater EB | `pcrmOp_eq_proj_halfspaces`, `pcrmOp_eq_proj_hyperplanes_of_strict`, `slater_localErrorBound` | [`Common/Circumcenter.lean`](Common/Circumcenter.lean) |
| Lemma 1, Defs. 4–5, Remark 1, Lemma 3 | `centralized_interp`, `isAdmissible_projY_projX`, `isAdmissible_deepKernel`, `pcrmOp_decrease_maxGap` | [`ecCRM/ecCRM/Basic.lean`](ecCRM/ecCRM/Basic.lean) |
| Theorem 1 (global convergence) | `ecCRM_global_convergence` | [`ecCRM/ecCRM/Convergence.lean`](ecCRM/ecCRM/Convergence.lean) |
| Lemmas 4–5, Theorem 2 (R-linear & Q-linear convergence) | `pcrm_linear_advance`, `ecCRM_single_step_rate`, `ecCRM_linear_convergence` | [`ecCRM/ecCRM/Convergence.lean`](ecCRM/ecCRM/Convergence.lean) |
| Remark 2 (strict rate improvements over $\beta_{\mathrm{cCRM}}$) | `ecCRM_deep_kernel_rates` | [`ecCRM/ecCRM/Convergence.lean`](ecCRM/ecCRM/Convergence.lean) |
| Smooth $C^1$ geometry, Lemmas 6–7 (`lemmanif` & PCRM superlinear advance) | `supporting_eq_tangent_near`, `c1_tangency_uniform`, `c1_tangency_limit`, `pcrm_superlinear_uniform`, `pcrm_superlinear_seq` | [`ecCRM/ecCRM/Superlinear.lean`](ecCRM/ecCRM/Superlinear.lean) |
| Theorems 3 & 4 (superlinear via $\operatorname{Im} T \subseteq P_Y(X)$ or $\alpha_k \to 0$) | `ecCRM_superlinear_of_range_subset`, `ecCRM_superlinear_of_vanishing_alpha` | [`ecCRM/ecCRM/Superlinear.lean`](ecCRM/ecCRM/Superlinear.lean) |

---

## Repository Structure

```text
.
├── Common.lean & Common/         # Shared projections, affine spaces, circumcenters, Fejér theory
├── Halpern/                      # Halpern iterations under Hölder error bounds
├── PCRM/                         # Parallelized CRM & F-SPM comparison
├── ecCRM/                        # Deep centralization (ecCRM): global, linear, superlinear
├── scripts/verify_axioms.lean    # Axiom audit across all libraries
├── lakefile.toml
├── lean-toolchain
└── lake-manifest.json
```

## Building and Verifying Locally

Requires [elan](https://github.com/leanprover/elan) (which installs the pinned Lean toolchain in `lean-toolchain`):

```sh
lake exe cache get                     # download precompiled Mathlib oleans
lake build                             # build Common, Halpern, PCRM, and ecCRM
lake env lean scripts/verify_axioms.lean   # audit axioms of all main theorems
```

Individual libraries can also be built separately (`lake build Common`, `lake build Halpern`, `lake build PCRM`, `lake build ecCRM`).
