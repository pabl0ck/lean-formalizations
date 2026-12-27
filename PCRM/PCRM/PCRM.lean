import PCRM.FSPM

/-!
# Parallel Circumcentered-Reflection Method (P-CRM) and Comparison with F-SPM (`PCRM.PCRM`)

This module formalizes Sections 3–4 of Barros, Behling, Guigues & Santos
(*Parallelizing the Circumcentered-Reflection Method*, `PCRM/manuscript.tex`):

* `pcrmAffOp U x` (`C_P(x)`): the P-CRM operator mapping `x` to the circumcenter of
  `{x, R_{U_1} x, …, R_{U_m} x}`.
* **Gram linear system characterization** (`isCircumcenterFin_iff_gram_system`):
  the linear system determining the circumcenter coefficients `α_1, …, α_m` (Section 3.1).
* **One-step convergence for hyperplanes** (`pcrmAffOp_mem_inter_of_hyperplanes`):
  when every `U_i` is a hyperplane and `x ∉ U_i`, `C_P(x) ∈ S` in one step (Section 3.1).
* **Lemma 8** (`metricProj_reflectAffineHull_isCircumcenterFin`,
  `pcrmAffOp_eq_metricProj_reflectAffineHull`):
  existence and uniqueness of `C_P(x)` as `P_{W_x}(s)` for every `s ∈ S`.
* **Lemma 9** (`pcrmAffOp_pythag_of_mem_reflectAffineHull`):
  `∀ w ∈ W_x, ‖C_P(x) - s‖^2 = ‖w - s‖^2 - ‖w - C_P(x)‖^2`.
* **Lemma 10** (`metricProj_pcrmAffOp_iterate`): `P_S(C_P^[k](x)) = P_S(x)` for all `k`.
* **Lemma 11** (`pcrmAffOp_norm_sq_sub_eq`, `pcrmAffOp_dist_sq_add_dist_sq_le`):
  `‖C_P(x) - P_S(x)‖^2 = ‖x - P_S(x)‖^2 - ‖x - C_P(x)‖^2` and
  `dist(C_P(x), U_i)^2 + dist(x, U_i)^2 ≤ ‖x - C_P(x)‖^2` for all `i`.
* **Lemma 12** (`pcrmAffOp_one_step_contraction`):
  `‖C_P(x) - P_S(x)‖ ≤ √(1 - r_m^(-2)) * ‖x - P_S(x)‖`.
* **Theorem 13** (`pcrmAffOp_linear_convergence`):
  linear convergence of P-CRM to `P_S(x)` with rate `r̂_P = √(1 - r_m^(-2)) ∈ (0, 1)`.
* **Proposition 14** (`pcrmAffOp_le_fspmOp_pointwise`, `contractionFactor_pcrmAffOp_le_fspmOp`,
  `contractionFactor_pcrmAffOp_le_iInf_fspmOp`):
  pointwise strict dominance `‖C_P(x) - P_S(x)‖^2 = ‖T_w(x) - P_S(x)‖^2 - ‖T_w(x) - C_P(x)‖^2`
  and optimal contraction-factor dominance `q_P ≤ q_F(w) < 1` and `q_P ≤ inf_w q_F(w)`.
* **Bridge to Halpern**: `pcrmAffOp_localDecrease` shows `C_P` satisfies the exact local-decrease
  condition with constant `c₀ = 1`.
-/

open Set Metric Filter Topology BigOperators Finset
open scoped RealInnerProductSpace Classical

namespace PCRM

open Common

section PCRMOperator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Parallel Circumcentered-Reflection Method (P-CRM) operator `C_P(x)` for `m` affine
subspaces `U_1, …, U_m`, defined as the circumcenter of `{x, R_{U_1} x, …, R_{U_m} x}`. -/
noncomputable def pcrmAffOp {m : ℕ} (U : Fin m → AffineSubspace ℝ E) (x : E) : E :=
  circumcenterFin (pcrmPts U x)

/-- **Gram linear system characterization of the `(m + 1)`-point circumcenter** (PCRM Section 3.1):
For `c = pts 0 + ∑_j α_j • (pts (j+1) - pts 0)`, `c` is the circumcenter of `pts` if and only if
`α` solves the Gram linear system
`∑_j α_j ⟪pts (j+1) - pts 0, pts (i+1) - pts 0⟫ = (1 / 2) ‖pts (i+1) - pts 0‖^2` for all `i`. -/
theorem isCircumcenterFin_iff_gram_system {m : ℕ} (pts : Fin (m + 1) → E) (α : Fin m → ℝ) :
    let c := pts 0 + ∑ j : Fin m, α j • (pts j.succ - pts 0)
    IsCircumcenterFin pts c ↔
      ∀ i : Fin m,
        ∑ j : Fin m, α j * ⟪pts j.succ - pts 0, pts i.succ - pts 0⟫ =
          (1 / 2 : ℝ) * ‖pts i.succ - pts 0‖ ^ 2 := by
  intro c
  have hc_sub : c - pts 0 = ∑ j : Fin m, α j • (pts j.succ - pts 0) := by
    simp only [c]; abel
  have hc_mem : c ∈ affineSpan ℝ (Set.range pts) := by
    let w : Fin (m + 1) → ℝ := Fin.cases (1 - ∑ j : Fin m, α j) α
    have hw_sum : ∑ k : Fin (m + 1), w k = 1 := by
      rw [Fin.sum_univ_succ]
      simp only [w, Fin.cases_zero, Fin.cases_succ]
      ring
    have hmem := affineSubspace_sum_mem (A := affineSpan ℝ (Set.range pts))
      (I := Finset.univ) (w := w) (y := pts)
      (fun k _ => subset_affineSpan ℝ _ (Set.mem_range_self k)) hw_sum
    have heq : ∑ k : Fin (m + 1), w k • pts k = c := by
      rw [Fin.sum_univ_succ]
      simp only [w, Fin.cases_zero, Fin.cases_succ, c, sub_smul, one_smul, smul_sub,
        Finset.sum_sub_distrib, ← Finset.sum_smul]
      abel
    rwa [heq] at hmem
  have hinner_eq : ∀ i : Fin m,
      ⟪c - pts 0, pts i.succ - pts 0⟫ =
        ∑ j : Fin m, α j * ⟪pts j.succ - pts 0, pts i.succ - pts 0⟫ := by
    intro i
    rw [hc_sub, sum_inner]
    apply Finset.sum_congr rfl
    intro j _
    rw [inner_smul_left]
    simp only [conj_trivial]
  have hequidist_iff : ∀ i : Fin m,
      ‖c - pts i.succ‖ = ‖c - pts 0‖ ↔
        ⟪c - pts 0, pts i.succ - pts 0⟫ = (1 / 2 : ℝ) * ‖pts i.succ - pts 0‖ ^ 2 := by
    intro i
    have hsq : ‖c - pts i.succ‖ ^ 2 =
        ‖c - pts 0‖ ^ 2 - 2 * ⟪c - pts 0, pts i.succ - pts 0⟫ + ‖pts i.succ - pts 0‖ ^ 2 := by
      have heq : c - pts i.succ = (c - pts 0) - (pts i.succ - pts 0) := by abel
      rw [heq, norm_sub_sq_real]
    constructor
    · intro h
      have hsqeq : ‖c - pts i.succ‖ ^ 2 = ‖c - pts 0‖ ^ 2 := by rw [h]
      linarith
    · intro h
      have hsqeq : ‖c - pts i.succ‖ ^ 2 = ‖c - pts 0‖ ^ 2 := by linarith
      nlinarith [norm_nonneg (c - pts i.succ), norm_nonneg (c - pts 0)]
  constructor
  · intro ⟨_, heq⟩ i
    rw [← hinner_eq i]
    exact (hequidist_iff i).mp (heq i.succ)
  · intro hgram
    refine ⟨hc_mem, fun k => ?_⟩
    refine Fin.cases rfl (fun i => ?_) k
    rw [hequidist_iff i, hinner_eq i]
    exact hgram i

/-- **PCRM Lemma 8 (i)** (`crmuni`): For every `s ∈ S = ⋂_i U_i`, the orthogonal projection
`P_{W_x}(s)` of `s` onto `W_x = aff{x, R_{U_1} x, …, R_{U_m} x}` is a circumcenter of
`{x, R_{U_1} x, …, R_{U_m} x}`. -/
theorem metricProj_reflectAffineHull_isCircumcenterFin [FiniteDimensional ℝ E] {m : ℕ}
    (U : Fin m → AffineSubspace ℝ E) (x : E) {s : E} (hs : s ∈ affInter U) :
    IsCircumcenterFin (pcrmPts U x) (metricProj (reflectAffineHull U x : Set E) s) := by
  have hW_ne : (reflectAffineHull U x : Set E).Nonempty := reflectAffineHull_nonempty U x
  have hW_cl : IsClosed (reflectAffineHull U x : Set E) := reflectAffineHull_isClosed U x
  set c := metricProj (reflectAffineHull U x : Set E) s
  refine ⟨metricProj_mem hW_ne hW_cl (reflectAffineHull U x).convex s, fun j => ?_⟩
  have hpyth : ∀ k : Fin (m + 1),
      ‖c - pcrmPts U x k‖ ^ 2 = ‖s - pcrmPts U x k‖ ^ 2 - ‖s - c‖ ^ 2 := by
    intro k
    have hk_mem : pcrmPts U x k ∈ reflectAffineHull U x :=
      show pcrmPts U x k ∈ affineSpan ℝ (Set.range (pcrmPts U x)) from
        subset_affineSpan ℝ _ (Set.mem_range_self k)
    have hp := metricProj_affine_pythag hW_ne hW_cl s hk_mem
    rw [norm_sub_rev c (pcrmPts U x k)]
    linarith
  have hdist_s : ‖s - pcrmPts U x j‖ = ‖s - pcrmPts U x 0‖ := by
    refine Fin.cases rfl (fun i => ?_) j
    rw [pcrmPts_succ, pcrmPts_zero, norm_sub_rev s (reflector (U i : Set E) x), norm_sub_rev s x]
    have hsi : s ∈ U i := (mem_affInter_iff U s).mp hs i
    exact (reflector_affine_norm_sub_eq ⟨s, hsi⟩ (affineSubspace_isClosed (U i)) x hsi).symm
  have hsq : ‖c - pcrmPts U x j‖ ^ 2 = ‖c - pcrmPts U x 0‖ ^ 2 := by
    rw [hpyth j, hpyth 0, hdist_s]
  nlinarith [norm_nonneg (c - pcrmPts U x j), norm_nonneg (c - pcrmPts U x 0)]

/-- **PCRM Lemma 8 (ii)** (`crmuni`): `C_P(x)` is the unique circumcenter of
`{x, R_{U_1} x, …, R_{U_m} x}` and equals `P_{W_x}(s)` for every `s ∈ S`. -/
theorem pcrmAffOp_eq_metricProj_reflectAffineHull [FiniteDimensional ℝ E] {m : ℕ}
    (U : Fin m → AffineSubspace ℝ E) (x : E) {s : E} (hs : s ∈ affInter U) :
    pcrmAffOp U x = metricProj (reflectAffineHull U x : Set E) s :=
  circumcenterFin_eq_of_isCircumcenterFin
    (metricProj_reflectAffineHull_isCircumcenterFin U x hs)

lemma pcrmAffOp_isCircumcenterFin [FiniteDimensional ℝ E] {m : ℕ}
    (U : Fin m → AffineSubspace ℝ E) (hS_ne : (affInter U : Set E).Nonempty) (x : E) :
    IsCircumcenterFin (pcrmPts U x) (pcrmAffOp U x) := by
  obtain ⟨s, hs⟩ := hS_ne
  rw [pcrmAffOp_eq_metricProj_reflectAffineHull U x hs]
  exact metricProj_reflectAffineHull_isCircumcenterFin U x hs

lemma pcrmAffOp_mem_reflectAffineHull [FiniteDimensional ℝ E] {m : ℕ}
    (U : Fin m → AffineSubspace ℝ E) (hS_ne : (affInter U : Set E).Nonempty) (x : E) :
    pcrmAffOp U x ∈ reflectAffineHull U x :=
  (pcrmAffOp_isCircumcenterFin U hS_ne x).1

lemma pcrmAffOp_eq_self_of_mem [FiniteDimensional ℝ E] {m : ℕ}
    (U : Fin m → AffineSubspace ℝ E) {s : E} (hs : s ∈ affInter U) :
    pcrmAffOp U s = s := by
  rw [pcrmAffOp_eq_metricProj_reflectAffineHull U s hs]
  exact metricProj_eq_self (reflectAffineHull_isClosed U s) (reflectAffineHull U s).convex
    (self_mem_reflectAffineHull U s)

/-- **One-step convergence of P-CRM for hyperplanes** (PCRM Section 3.1):
If every `U_i` is a hyperplane `{z | ⟪a_i, z⟫ = b_i}` (`a_i ≠ 0`), `S = ⋂_i U_i ≠ ∅`,
and `x ∉ U_i` for all `i`, then `C_P(x) ∈ S` in a single step! -/
theorem pcrmAffOp_mem_inter_of_hyperplanes [FiniteDimensional ℝ E] {m : ℕ}
    (U : Fin m → AffineSubspace ℝ E) (hS_ne : (affInter U : Set E).Nonempty)
    (a : Fin m → E) (b : Fin m → ℝ)
    (ha : ∀ i, a i ≠ 0)
    (hhyper : ∀ i z, z ∈ U i ↔ ⟪a i, z⟫ = b i)
    {x : E} (hx : ∀ i, x ∉ U i) :
    pcrmAffOp U x ∈ affInter U := by
  rw [mem_affInter_iff]
  intro i
  obtain ⟨s, hs⟩ := hS_ne
  have hsi : s ∈ U i := (mem_affInter_iff U s).mp hs i
  set p := x - ((⟪a i, x⟫ - b i) / ‖a i‖ ^ 2) • a i
  have ha_sq : ‖a i‖ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr (ha i)))
  have hp_mem : p ∈ U i := by
    rw [hhyper i]
    simp only [p, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    rw [div_mul_cancel₀ _ ha_sq]
    ring
  have hp_eq : p = metricProj (U i : Set E) x := by
    rw [metricProj_affine_inner_eq_zero_iff ⟨s, hsi⟩ (affineSubspace_isClosed (U i)) hp_mem]
    intro z hz
    have hxp : x - p = ((⟪a i, x⟫ - b i) / ‖a i‖ ^ 2) • a i := by simp only [p]; abel
    rw [hxp, inner_smul_left, inner_sub_right, (hhyper i z).mp hz, (hhyper i p).mp hp_mem,
      sub_self, mul_zero]
  set c := pcrmAffOp U x
  have hequi : ‖c - reflector (U i : Set E) x‖ = ‖c - x‖ := by
    simpa [pcrmPts_succ, pcrmPts_zero] using (pcrmAffOp_isCircumcenterFin U ⟨s, hs⟩ x).2 i.succ
  have h1 : c - reflector (U i : Set E) x = (c - p) + (x - p) := by
    simp only [reflector, ← hp_eq, two_smul]; abel
  have h2 : c - x = (c - p) - (x - p) := by abel
  have horth : ⟪c - p, x - p⟫ = 0 := by
    have hsq1 : ‖c - reflector (U i : Set E) x‖ ^ 2 =
        ‖c - p‖ ^ 2 + 2 * ⟪c - p, x - p⟫ + ‖x - p‖ ^ 2 := by
      rw [h1, norm_add_sq_real]
    have hsq2 : ‖c - x‖ ^ 2 = ‖c - p‖ ^ 2 - 2 * ⟪c - p, x - p⟫ + ‖x - p‖ ^ 2 := by
      rw [h2, norm_sub_sq_real]
    have hsqeq : ‖c - reflector (U i : Set E) x‖ ^ 2 = ‖c - x‖ ^ 2 := by rw [hequi]
    linarith
  have hxp : x - p = ((⟪a i, x⟫ - b i) / ‖a i‖ ^ 2) • a i := by simp only [p]; abel
  rw [hxp, inner_smul_right] at horth
  have hcoeff_ne : (⟪a i, x⟫ - b i) / ‖a i‖ ^ 2 ≠ 0 := by
    apply div_ne_zero _ ha_sq
    intro h0
    exact hx i ((hhyper i x).mpr (sub_eq_zero.mp h0))
  have ha_orth : ⟪c - p, a i⟫ = 0 := (mul_eq_zero.mp horth).resolve_left hcoeff_ne
  rw [real_inner_comm, inner_sub_right, (hhyper i p).mp hp_mem] at ha_orth
  exact (hhyper i c).mpr (sub_eq_zero.mp ha_orth)

/-- **PCRM Lemma 9** (`lemwx`): For every `s ∈ S` and every `w ∈ W_x`,
`‖C_P(x) - s‖^2 = ‖w - s‖^2 - ‖w - C_P(x)‖^2`. -/
theorem pcrmAffOp_pythag_of_mem_reflectAffineHull [FiniteDimensional ℝ E] {m : ℕ}
    (U : Fin m → AffineSubspace ℝ E) (x : E) {s : E} (hs : s ∈ affInter U)
    {w : E} (hw : w ∈ reflectAffineHull U x) :
    ‖pcrmAffOp U x - s‖ ^ 2 = ‖w - s‖ ^ 2 - ‖w - pcrmAffOp U x‖ ^ 2 := by
  rw [pcrmAffOp_eq_metricProj_reflectAffineHull U x hs]
  have hp := metricProj_affine_pythag (reflectAffineHull_nonempty U x)
    (reflectAffineHull_isClosed U x) s hw
  rw [norm_sub_rev (metricProj (reflectAffineHull U x : Set E) s) s, norm_sub_rev w s]
  exact hp

/-- **PCRM Lemma 10** (one step): `P_S(C_P(x)) = P_S(x)`. -/
lemma metricProj_pcrmAffOp [FiniteDimensional ℝ E] {m : ℕ}
    (U : Fin m → AffineSubspace ℝ E) (hS_ne : (affInter U : Set E).Nonempty) (x : E) :
    metricProj (affInter U : Set E) (pcrmAffOp U x) = metricProj (affInter U : Set E) x :=
  metricProj_inter_of_mem_reflectAffineHull U hS_ne (pcrmAffOp_mem_reflectAffineHull U hS_ne x)

/-- **PCRM Lemma 10** (`induccrm`): `P_S(C_P^[k](x)) = P_S(x)` for all `k : ℕ`. -/
theorem metricProj_pcrmAffOp_iterate [FiniteDimensional ℝ E] {m : ℕ}
    (U : Fin m → AffineSubspace ℝ E) (hS_ne : (affInter U : Set E).Nonempty) (x : E) (k : ℕ) :
    metricProj (affInter U : Set E) ((pcrmAffOp U)^[k] x) = metricProj (affInter U : Set E) x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', metricProj_pcrmAffOp U hS_ne, ih]

/-- **PCRM Lemma 11 (i)** (`lemdistuni`):
`‖C_P(x) - P_S(x)‖^2 = ‖x - P_S(x)‖^2 - ‖x - C_P(x)‖^2`. -/
theorem pcrmAffOp_norm_sq_sub_eq [FiniteDimensional ℝ E] {m : ℕ}
    (U : Fin m → AffineSubspace ℝ E) (hS_ne : (affInter U : Set E).Nonempty) (x : E) :
    ‖pcrmAffOp U x - metricProj (affInter U : Set E) x‖ ^ 2 =
      ‖x - metricProj (affInter U : Set E) x‖ ^ 2 - ‖x - pcrmAffOp U x‖ ^ 2 :=
  pcrmAffOp_pythag_of_mem_reflectAffineHull U x
    (metricProj_mem hS_ne (affInter_isClosed U) (affInter_convex U) x)
    (self_mem_reflectAffineHull U x)

/-- **PCRM Lemma 11 (ii)** (`lemdistuni`, with exact orthogonal decomposition):
For every `i : Fin m`,
`dist(C_P(x), U_i)^2 + dist(x, U_i)^2 ≤ ‖x - C_P(x)‖^2`. -/
theorem pcrmAffOp_dist_sq_add_dist_sq_le [FiniteDimensional ℝ E] {m : ℕ}
    (U : Fin m → AffineSubspace ℝ E) (hS_ne : (affInter U : Set E).Nonempty)
    (x : E) (i : Fin m) :
    Metric.infDist (pcrmAffOp U x) (U i : Set E) ^ 2 +
        Metric.infDist x (U i : Set E) ^ 2 ≤
      ‖x - pcrmAffOp U x‖ ^ 2 := by
  obtain ⟨s, hs⟩ := hS_ne
  have hsi : s ∈ U i := (mem_affInter_iff U s).mp hs i
  have hUi_ne : (U i : Set E).Nonempty := ⟨s, hsi⟩
  have hUi_cl : IsClosed (U i : Set E) := affineSubspace_isClosed (U i)
  set c := pcrmAffOp U x
  set px := metricProj (U i : Set E) x
  set pc := metricProj (U i : Set E) c
  have hpx : px ∈ U i := metricProj_mem hUi_ne hUi_cl (U i).convex x
  have hpc : pc ∈ U i := metricProj_mem hUi_ne hUi_cl (U i).convex c
  -- Pairwise orthogonality of u = x - px, v = px - pc, w = pc - c:
  have huv : ⟪x - px, px - pc⟫ = 0 := by
    have h1 := metricProj_affine_inner_eq_zero hUi_ne hUi_cl x hpc
    have heq : px - pc = -(pc - px) := by abel
    rw [heq, inner_neg_right, h1, neg_zero]
  have hwv : ⟪pc - c, px - pc⟫ = 0 := by
    have h1 := metricProj_affine_inner_eq_zero hUi_ne hUi_cl c hpx
    have heq : pc - c = -(c - pc) := by abel
    rw [heq, inner_neg_left, h1, neg_zero]
  have huw : ⟪x - px, pc - c⟫ = 0 := by
    -- Equidistance ‖c - R_{U_i} x‖ = ‖c - x‖ gives ⟪c - px, x - px⟫ = 0
    have hequi : ‖c - reflector (U i : Set E) x‖ = ‖c - x‖ := by
      simpa [pcrmPts_succ, pcrmPts_zero] using (pcrmAffOp_isCircumcenterFin U ⟨s, hs⟩ x).2 i.succ
    have h1 : c - reflector (U i : Set E) x = (c - px) + (x - px) := by
      simp only [reflector, px, two_smul]; abel
    have h2 : c - x = (c - px) - (x - px) := by abel
    have hcpx : ⟪c - px, x - px⟫ = 0 := by
      have hsq1 : ‖c - reflector (U i : Set E) x‖ ^ 2 =
          ‖c - px‖ ^ 2 + 2 * ⟪c - px, x - px⟫ + ‖x - px‖ ^ 2 := by
        rw [h1, norm_add_sq_real]
      have hsq2 : ‖c - x‖ ^ 2 = ‖c - px‖ ^ 2 - 2 * ⟪c - px, x - px⟫ + ‖x - px‖ ^ 2 := by
        rw [h2, norm_sub_sq_real]
      have hsqeq : ‖c - reflector (U i : Set E) x‖ ^ 2 = ‖c - x‖ ^ 2 := by rw [hequi]
      linarith
    have hsplit : pc - c = (pc - px) - (c - px) := by abel
    rw [hsplit, inner_sub_right, real_inner_comm (c - px) (x - px), hcpx, sub_zero]
    exact metricProj_affine_inner_eq_zero hUi_ne hUi_cl x hpc
  have hdecomp : x - c = (x - px) + ((px - pc) + (pc - c)) := by abel
  have hnorm_sq : ‖x - c‖ ^ 2 = ‖x - px‖ ^ 2 + ‖px - pc‖ ^ 2 + ‖pc - c‖ ^ 2 := by
    rw [hdecomp, norm_add_sq_real, norm_add_sq_real, inner_add_right, huv, huw,
      real_inner_comm (pc - c) (px - pc), hwv]
    ring
  rw [← metricProj_norm_eq_infDist hUi_ne hUi_cl (U i).convex c,
    ← metricProj_norm_eq_infDist hUi_ne hUi_cl (U i).convex x,
    norm_sub_rev c pc]
  linarith [sq_nonneg ‖px - pc‖]

/-- **Bridge to Halpern**: `pcrmAffOp U` satisfies the exact local-decrease inequality
`‖C_P(x) - s‖^2 ≤ ‖x - s‖^2 - (max_i dist(x, U_i))^2` with constant `c₀ = 1` for every `s ∈ S`. -/
theorem pcrmAffOp_localDecrease [FiniteDimensional ℝ E] {m : ℕ} [NeZero m]
    (U : Fin m → AffineSubspace ℝ E) {s : E} (hs : s ∈ affInter U) (x : E) :
    ‖pcrmAffOp U x - s‖ ^ 2 ≤
      ‖x - s‖ ^ 2 - (maxViolation (fun i => (U i : Set E)) x) ^ 2 := by
  have hpyth := pcrmAffOp_pythag_of_mem_reflectAffineHull U x hs (self_mem_reflectAffineHull U x)
  obtain ⟨i0, hi0⟩ := exists_eq_maxViolation (fun i => (U i : Set E)) x
  have hdist := pcrmAffOp_dist_sq_add_dist_sq_le U ⟨s, hs⟩ x i0
  rw [hi0] at hdist
  linarith [sq_nonneg (Metric.infDist (pcrmAffOp U x) (U i0 : Set E))]

/-- **PCRM Lemma 12** (`cvcspm`):
Given `r > 1` satisfying the affine error bound `‖x - P_S x‖ ≤ r * max_i dist(x, U_i)`,
P-CRM contracts distance to `S` at every point by `r̂_P = √(1 - 1 / r^2) ∈ (0, 1)`. -/
theorem pcrmAffOp_one_step_contraction [FiniteDimensional ℝ E] {m : ℕ} [NeZero m]
    (U : Fin m → AffineSubspace ℝ E) (hS_ne : (affInter U : Set E).Nonempty)
    {r : ℝ} (hr1 : 1 < r)
    (heb : ∀ x : E, ‖x - metricProj (affInter U : Set E) x‖ ≤
      r * maxViolation (fun i => (U i : Set E)) x) :
    let rP := Real.sqrt (1 - 1 / r ^ 2)
    0 < rP ∧ rP < 1 ∧
      ∀ x : E, ‖pcrmAffOp U x - metricProj (affInter U : Set E) x‖ ≤
        rP * ‖x - metricProj (affInter U : Set E) x‖ := by
  have hr_pos : 0 < r := lt_trans zero_lt_one hr1
  have hr2_gt1 : 1 < r ^ 2 := by nlinarith
  have hinv_pos : 0 < 1 / r ^ 2 := by positivity
  have hinv_lt1 : 1 / r ^ 2 < 1 := (div_lt_one (by positivity)).mpr hr2_gt1
  have hrad_pos : 0 < 1 - 1 / r ^ 2 := by linarith
  have hrad_lt1 : 1 - 1 / r ^ 2 < 1 := by linarith
  refine ⟨Real.sqrt_pos.mpr hrad_pos, ?_, fun x => ?_⟩
  · calc Real.sqrt (1 - 1 / r ^ 2)
        < Real.sqrt 1 := Real.sqrt_lt_sqrt (le_of_lt hrad_pos) hrad_lt1
      _ = 1 := Real.sqrt_one
  · set sstar := metricProj (affInter U : Set E) x
    have hsstar : sstar ∈ affInter U :=
      metricProj_mem hS_ne (affInter_isClosed U) (affInter_convex U) x
    have hdec := pcrmAffOp_localDecrease U hsstar x
    have heb_sq : ‖x - sstar‖ ^ 2 / r ^ 2 ≤ (maxViolation (fun i => (U i : Set E)) x) ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : ‖x - sstar‖ ≤ r * maxViolation (fun i => (U i : Set E)) x := heb x
      have hmv_nn : 0 ≤ maxViolation (fun i => (U i : Set E)) x :=
        maxViolation_nonneg (fun i => (U i : Set E)) x
      have hr_mv_nn : 0 ≤ r * maxViolation (fun i => (U i : Set E)) x :=
        mul_nonneg (le_of_lt hr_pos) hmv_nn
      have h2 : ‖x - sstar‖ ^ 2 ≤ (r * maxViolation (fun i => (U i : Set E)) x) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (x - sstar)]) h1
      have hsq_eq : (r * maxViolation (fun i => (U i : Set E)) x) ^ 2 =
          (maxViolation (fun i => (U i : Set E)) x) ^ 2 * r ^ 2 := by ring
      linarith
    have hsq_le : ‖pcrmAffOp U x - sstar‖ ^ 2 ≤
        (Real.sqrt (1 - 1 / r ^ 2) * ‖x - sstar‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hrad_pos)]
      have heq : (1 - 1 / r ^ 2) * ‖x - sstar‖ ^ 2 = ‖x - sstar‖ ^ 2 - ‖x - sstar‖ ^ 2 / r ^ 2 := by
        ring
      rw [heq]; linarith
    have hrhs_nn : 0 ≤ Real.sqrt (1 - 1 / r ^ 2) * ‖x - sstar‖ :=
      mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    nlinarith [norm_nonneg (pcrmAffOp U x - sstar)]

/-- **PCRM Theorem 13** (`cvcspmt`):
There exists `r̂_P ∈ (0, 1)` such that for every starting point `x : E`, the P-CRM sequence
`x_k = C_P^[k](x)` satisfies `‖x_k - P_S(x)‖ ≤ r̂_P ^ k * ‖x - P_S(x)‖` and converges to `P_S(x)`. -/
theorem pcrmAffOp_linear_convergence [FiniteDimensional ℝ E] {m : ℕ} [NeZero m]
    (U : Fin m → AffineSubspace ℝ E) (hS_ne : (affInter U : Set E).Nonempty) :
    ∃ rP : ℝ, 0 < rP ∧ rP < 1 ∧
      (∀ (x : E) (k : ℕ),
        ‖(pcrmAffOp U)^[k] x - metricProj (affInter U : Set E) x‖ ≤
          rP ^ k * ‖x - metricProj (affInter U : Set E) x‖) ∧
      (∀ x : E, Tendsto (fun k => (pcrmAffOp U)^[k] x) atTop
        (𝓝 (metricProj (affInter U : Set E) x))) := by
  have hS_ne_inter : (interSet (fun i => (U i : Set E))).Nonempty := by rwa [← affInter_coe]
  obtain ⟨r, hr1, heb⟩ := affine_inter_error_bound U hS_ne_inter
  have heb' : ∀ x : E, ‖x - metricProj (affInter U : Set E) x‖ ≤
      r * maxViolation (fun i => (U i : Set E)) x := fun x => by rw [affInter_coe]; exact heb x
  obtain ⟨hrP0, hrP1, hone⟩ := pcrmAffOp_one_step_contraction U hS_ne hr1 heb'
  set rP := Real.sqrt (1 - 1 / r ^ 2)
  have hiter : ∀ (x : E) (k : ℕ),
      ‖(pcrmAffOp U)^[k] x - metricProj (affInter U : Set E) x‖ ≤
        rP ^ k * ‖x - metricProj (affInter U : Set E) x‖ := by
    intro x k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      have hproj_k : metricProj (affInter U : Set E) ((pcrmAffOp U)^[k] x) =
          metricProj (affInter U : Set E) x :=
        metricProj_pcrmAffOp_iterate U hS_ne x k
      calc ‖pcrmAffOp U ((pcrmAffOp U)^[k] x) - metricProj (affInter U : Set E) x‖
          = ‖pcrmAffOp U ((pcrmAffOp U)^[k] x) -
              metricProj (affInter U : Set E) ((pcrmAffOp U)^[k] x)‖ := by rw [hproj_k]
        _ ≤ rP * ‖(pcrmAffOp U)^[k] x -
              metricProj (affInter U : Set E) ((pcrmAffOp U)^[k] x)‖ := hone _
        _ = rP * ‖(pcrmAffOp U)^[k] x - metricProj (affInter U : Set E) x‖ := by rw [hproj_k]
        _ ≤ rP * (rP ^ k * ‖x - metricProj (affInter U : Set E) x‖) :=
            mul_le_mul_of_nonneg_left ih (le_of_lt hrP0)
        _ = rP * rP ^ k * ‖x - metricProj (affInter U : Set E) x‖ := by ring
  refine ⟨rP, hrP0, hrP1, hiter, fun x => ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hpow : Tendsto (fun k : ℕ => rP ^ k * ‖x - metricProj (affInter U : Set E) x‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hrP0) hrP1).mul_const
      ‖x - metricProj (affInter U : Set E) x‖
  exact squeeze_zero (fun _ => norm_nonneg _) (hiter x) hpow

/-! ### Comparison of P-CRM and F-SPM (Proposition 14) -/

/-- **PCRM Proposition 14 (pointwise dominance)**:
For every admissible F-SPM weight `w` and every `x : E`,
`‖C_P(x) - P_S(x)‖^2 = ‖T_w(x) - P_S(x)‖^2 - ‖T_w(x) - C_P(x)‖^2`,
and in particular `‖C_P(x) - P_S(x)‖ ≤ ‖T_w(x) - P_S(x)‖`. -/
theorem pcrmAffOp_le_fspmOp_pointwise [FiniteDimensional ℝ E] {m : ℕ}
    (w : FSPMWeights m) (U : Fin m → AffineSubspace ℝ E)
    (hS_ne : (affInter U : Set E).Nonempty) (x : E) :
    ‖pcrmAffOp U x - metricProj (affInter U : Set E) x‖ ^ 2 =
      ‖fspmOp w U x - metricProj (affInter U : Set E) x‖ ^ 2 -
        ‖fspmOp w U x - pcrmAffOp U x‖ ^ 2 ∧
    ‖pcrmAffOp U x - metricProj (affInter U : Set E) x‖ ≤
      ‖fspmOp w U x - metricProj (affInter U : Set E) x‖ := by
  have hpyth := pcrmAffOp_pythag_of_mem_reflectAffineHull U x
    (metricProj_mem hS_ne (affInter_isClosed U) (affInter_convex U) x)
    (fspmOp_mem_reflectAffineHull w U x)
  refine ⟨hpyth, ?_⟩
  nlinarith [sq_nonneg ‖fspmOp w U x - pcrmAffOp U x‖,
    norm_nonneg (pcrmAffOp U x - metricProj (affInter U : Set E) x),
    norm_nonneg (fspmOp w U x - metricProj (affInter U : Set E) x)]

/-- **PCRM Proposition 14 (contraction-factor dominance)** (`prop:comparison`):
For every admissible weight `w`, the optimal contraction factor of P-CRM satisfies
`q_P ≤ q_F(w) < 1`. -/
theorem contractionFactor_pcrmAffOp_le_fspmOp [FiniteDimensional ℝ E] {m : ℕ} [NeZero m]
    (w : FSPMWeights m) (U : Fin m → AffineSubspace ℝ E)
    (hS_ne : (affInter U : Set E).Nonempty) :
    contractionFactor (pcrmAffOp U) (affInter U : Set E) ≤
      contractionFactor (fspmOp w U) (affInter U : Set E) ∧
    contractionFactor (fspmOp w U) (affInter U : Set E) < 1 := by
  have hS_ne_inter : (interSet (fun i => (U i : Set E))).Nonempty := by rwa [← affInter_coe]
  obtain ⟨r, hr1, heb⟩ := affine_inter_error_bound U hS_ne_inter
  have heb' : ∀ x : E, ‖x - metricProj (affInter U : Set E) x‖ ≤
      r * maxViolation (fun i => (U i : Set E)) x := fun x => by rw [affInter_coe]; exact heb x
  obtain ⟨hrF0, hrF1, hone⟩ := fspmOp_one_step_contraction w U hS_ne hr1 heb'
  refine ⟨contractionFactor_mono (le_of_lt hrF0) hone
    (fun x => (pcrmAffOp_le_fspmOp_pointwise w U hS_ne x).2),
    lt_of_le_of_lt (contractionFactor_le_of_bound (le_of_lt hrF0) hone) hrF1⟩

/-- **PCRM Proposition 14 (infimum over all F-SPM weights)**:
`q_P ≤ inf_w q_F(w)` over all admissible F-SPM weight vectors `w : FSPMWeights m`. -/
theorem contractionFactor_pcrmAffOp_le_iInf_fspmOp [FiniteDimensional ℝ E] {m : ℕ} [NeZero m]
    (U : Fin m → AffineSubspace ℝ E) (hS_ne : (affInter U : Set E).Nonempty) :
    contractionFactor (pcrmAffOp U) (affInter U : Set E) ≤
      ⨅ w : FSPMWeights m, contractionFactor (fspmOp w U) (affInter U : Set E) := by
  have : Nonempty (FSPMWeights m) := ⟨FSPMWeights.uniform m⟩
  exact le_ciInf fun w => (contractionFactor_pcrmAffOp_le_fspmOp w U hS_ne).1

end PCRMOperator

end PCRM
