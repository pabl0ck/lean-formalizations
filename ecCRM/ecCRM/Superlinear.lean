import ecCRM.Convergence
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Topology.Order.IntermediateValue

/-!
# Superlinear Convergence of ecCRM near Smooth `C¹` Boundaries (`ecCRM.Superlinear`)

This module formalizes Assumption 2, Lemmas 6–7, and Theorems 3–4 of Barros (*Deep Centralization
for the Circumcentered Reflection Method*, `ecCRM/manuscript.tex`), proving every geometric and
analytic estimate — including the `C¹` manifold tangency limit (`lemmanif`) and the coincidence
of supporting and tangent hyperplanes — completely from first principles with zero custom axioms:

* `grad g x`: Riesz gradient `(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ g x)`.
* `IsC1BoundaryNear X zbar g`: regular `C¹` local defining function (`ContDiffAt ℝ 1 g zbar`,
  `g zbar = 0`, `fderiv ℝ g zbar ≠ 0`, and `x ∈ X ↔ g x ≤ 0` near `zbar`).
* **Supporting hyperplane = tangent hyperplane** (`supporting_eq_tangent_near`): for `w ∉ X`
  close to `zbar`, `g (P_X w) = 0` and `w - P_X w = λ • grad g (P_X w)` for some `λ > 0`.
* **Lemma 6 (`lemmanif`)** (`c1_tangency_uniform`, `c1_tangency_limit`):
  for a `C¹` hypersurface `M = {x | g x = 0}`, points `z` on the tangent hyperplane at `q ∈ M`
  satisfy `dist(z, M) / ‖z - q‖ → 0` uniformly near `zbar`.
* **Lemma 7 (`lem:PCRM-superlinear-ecCRM`)** (`pcrm_superlinear_uniform`, `pcrm_superlinear_seq`):
  under Slater interiority and `C¹` boundaries around `zbar`, strictly centralized points `w → zbar`
  satisfy `dist(PCRM(w), S) / dist(w, S) → 0`.
* **Theorem 3 (`thm:ecCRM-superlinear-T`)** (`ecCRM_superlinear_of_range_subset`):
  admissible `T` with `Im(T) ⊆ P_Y(X)` and arbitrary `(α_k) ⊂ (0, 1)` gives superlinear
  convergence of both `(dist(z_k, S))` and `(z_k)`.
* **Theorem 4 (`thm:ecCRM-superlinear-alpha`)** (`ecCRM_superlinear_of_vanishing_alpha`):
  any admissible `T` with `α_k → 0` gives superlinear convergence of both `(dist(z_k, S))`
  and `(z_k)`.
-/

open Set Metric Filter Topology Real
open scoped RealInnerProductSpace Classical

namespace ecCRM

open Common

section SmoothGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Riesz gradient `∇g(x)` of a scalar function `g : E → ℝ` in a real Hilbert space. -/
noncomputable def grad (g : E → ℝ) (x : E) : E :=
  (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ g x)

lemma inner_grad_eq_fderiv (g : E → ℝ) (x v : E) :
    ⟪grad g x, v⟫ = fderiv ℝ g x v :=
  InnerProductSpace.toDual_symm_apply

lemma norm_grad_eq_norm_fderiv (g : E → ℝ) (x : E) :
    ‖grad g x‖ = ‖fderiv ℝ g x‖ :=
  (InnerProductSpace.toDual ℝ E).symm.norm_map (fderiv ℝ g x)

/-- Regular `C¹` sublevel representation of a set `X` near a boundary point `zbar`:
`g` is `C¹` at `zbar` with `g zbar = 0`, `fderiv ℝ g zbar ≠ 0`, and near `zbar` we have
`x ∈ X ↔ g x ≤ 0`. -/
structure IsC1BoundaryNear (X : Set E) (zbar : E) (g : E → ℝ) : Prop where
  contDiff : ContDiffAt ℝ 1 g zbar
  zero_at : g zbar = 0
  fderiv_ne_zero : fderiv ℝ g zbar ≠ 0
  sublevel_near : ∃ r > 0, ∀ x ∈ Metric.ball zbar r, x ∈ X ↔ g x ≤ 0

omit [CompleteSpace E] in
/-- Helper: from `ContDiffAt ℝ 1 g zbar` extract a ball `Metric.ball zbar r₁` on which
`HasFDerivAt g (fderiv ℝ g x) x` holds and `‖fderiv ℝ g x - fderiv ℝ g zbar‖ ≤ η`. -/
lemma contDiffAt_one_ball_fderiv_bound {g : E → ℝ} {zbar : E}
    (hg : ContDiffAt ℝ 1 g zbar) {η : ℝ} (hη : 0 < η) :
    ∃ r₁ > 0, ∀ x ∈ Metric.ball zbar r₁,
      HasFDerivAt g (fderiv ℝ g x) x ∧ ‖fderiv ℝ g x - fderiv ℝ g zbar‖ ≤ η := by
  have hg' : ContDiffAt ℝ ((0 : ℕ) + 1) g zbar := by simpa using hg
  obtain ⟨f', ⟨u, hu_nhds, hf'_deriv⟩, hf'_cd⟩ := (contDiffAt_succ_iff_hasFDerivAt).mp hg'
  have hf'_cont : ContinuousAt f' zbar := hf'_cd.continuousAt
  have hball_f' : ∀ᶠ x in 𝓝 zbar, ‖f' x - f' zbar‖ < η := by
    have := hf'_cont.tendsto.eventually (Metric.ball_mem_nhds (f' zbar) hη)
    filter_upwards [this] with x hx
    rwa [dist_eq_norm] at hx
  have hcomb : ∀ᶠ x in 𝓝 zbar, x ∈ u ∧ ‖f' x - f' zbar‖ < η :=
    Filter.Eventually.and hu_nhds hball_f'
  rw [Metric.eventually_nhds_iff] at hcomb
  obtain ⟨r₁, hr₁, hball⟩ := hcomb
  have hz_in_u : zbar ∈ u := (hball (by simp [hr₁])).1
  have hfz_eq : fderiv ℝ g zbar = f' zbar := (hf'_deriv zbar hz_in_u).fderiv
  refine ⟨r₁, hr₁, fun x hx => ?_⟩
  have hxu := hball (by simpa [Metric.mem_ball] using hx)
  have hfd_x : HasFDerivAt g (f' x) x := hf'_deriv x hxu.1
  have hfx_eq : fderiv ℝ g x = f' x := hfd_x.fderiv
  rw [hfx_eq, hfz_eq]
  exact ⟨hfd_x, le_of_lt hxu.2⟩

/-- **Uniform `C¹` tangency estimate** (strengthened uniform form of **ecCRM Lemma 6 / `lemmanif`**):
If `ContDiffAt ℝ 1 g zbar`, `g zbar = 0`, and `fderiv ℝ g zbar ≠ 0`, then for every `r₀ > 0`
and `ε > 0`, there exists `δ ∈ (0, r₀)` such that for all `q, z ∈ Metric.ball zbar δ` with
`g q = 0` and `⟪z - q, grad g q⟫ = 0`, there exists `p ∈ Metric.ball zbar r₀` with `g p = 0`
and `‖z - p‖ ≤ ε * ‖z - q‖` (hence `dist(z, {x | g x = 0}) ≤ ε * ‖z - q‖`). -/
theorem c1_tangency_uniform {g : E → ℝ} {zbar : E}
    (hg : ContDiffAt ℝ 1 g zbar) (hfne : fderiv ℝ g zbar ≠ 0)
    {r₀ : ℝ} (hr₀ : 0 < r₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, δ < r₀ ∧
      ∀ q ∈ Metric.ball zbar δ, g q = 0 →
      ∀ z ∈ Metric.ball zbar δ, ⟪z - q, grad g q⟫ = 0 →
      ∃ p ∈ Metric.ball zbar r₀, g p = 0 ∧ ‖z - p‖ ≤ ε * ‖z - q‖ := by
  set m₀ := ‖fderiv ℝ g zbar‖
  have hm₀ : 0 < m₀ := norm_pos_iff.mpr hfne
  set η := min (m₀ / 16) (ε * m₀ / 8)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  obtain ⟨r₁, hr₁, hball₁⟩ := contDiffAt_one_ball_fderiv_bound hg hη
  set R := min r₀ r₁
  have hR : 0 < R := lt_min hr₀ hr₁
  have hballR : ∀ x ∈ Metric.ball zbar R,
      HasFDerivAt g (fderiv ℝ g x) x ∧ ‖fderiv ℝ g x - fderiv ℝ g zbar‖ ≤ η := fun x hx =>
    hball₁ x (Metric.ball_subset_ball (min_le_right _ _) hx)
  refine ⟨R / 4, by positivity, lt_of_lt_of_le (by linarith : R / 4 < R) (min_le_left r₀ r₁), ?_⟩
  intro q hq hgq z hz horth
  have hqR : q ∈ Metric.ball zbar R := Metric.ball_subset_ball (by linarith) hq
  have hzR : z ∈ Metric.ball zbar R := Metric.ball_subset_ball (by linarith) hz
  set v := grad g q
  have hv_norm : ‖v‖ = ‖fderiv ℝ g q‖ := norm_grad_eq_norm_fderiv g q
  have hv_ge : m₀ / 2 ≤ ‖v‖ := by
    have hdiff := (hballR q hqR).2
    have htri : m₀ ≤ ‖fderiv ℝ g q‖ + ‖fderiv ℝ g q - fderiv ℝ g zbar‖ := by
      have h1 := norm_sub_le (fderiv ℝ g q) (fderiv ℝ g q - fderiv ℝ g zbar)
      simpa only [m₀, sub_sub_cancel] using h1
    have hη1 : η ≤ m₀ / 16 := min_le_left _ _
    linarith
  have hv_pos : 0 < ‖v‖ := lt_of_lt_of_le (by positivity) hv_ge
  -- MVT on h(x) = g x - fderiv ℝ g q (x - q) over Metric.ball zbar R:
  let h : E → ℝ := fun x => g x - fderiv ℝ g q (x - q)
  have hh_mvt : ∀ x ∈ Metric.ball zbar R, ∀ y ∈ Metric.ball zbar R,
      |h y - h x| ≤ (2 * η) * ‖y - x‖ := by
    intro x hx y hy
    have hderiv : ∀ u ∈ Metric.ball zbar R,
        HasFDerivWithinAt h (fderiv ℝ g u - fderiv ℝ g q) (Metric.ball zbar R) u := by
      intro u hu
      have h1 : HasFDerivAt g (fderiv ℝ g u) u := (hballR u hu).1
      have h2 : HasFDerivAt (fun w : E => fderiv ℝ g q (w - q)) (fderiv ℝ g q) u := by
        have hsub : HasFDerivAt (fun w : E => w - q) (ContinuousLinearMap.id ℝ E) u :=
          (hasFDerivAt_id u).sub_const q
        have hcomp := (fderiv ℝ g q).hasFDerivAt.comp u hsub
        simpa [Function.comp_def] using hcomp
      exact (h1.sub h2).hasFDerivWithinAt
    have hnorm : ∀ u ∈ Metric.ball zbar R, ‖fderiv ℝ g u - fderiv ℝ g q‖ ≤ 2 * η := by
      intro u hu
      have heq : fderiv ℝ g u - fderiv ℝ g q =
          (fderiv ℝ g u - fderiv ℝ g zbar) - (fderiv ℝ g q - fderiv ℝ g zbar) := by abel
      rw [heq]
      exact le_trans (norm_sub_le _ _) (by linarith [(hballR u hu).2, (hballR q hqR).2])
    simpa only [Real.norm_eq_abs] using
      (convex_ball zbar R).norm_image_sub_le_of_norm_hasFDerivWithin_le hderiv hnorm hx hy
  -- Bound |g z| ≤ (2 * η) * ‖z - q‖
  have hhz : h z = g z := by
    change g z - fderiv ℝ g q (z - q) = g z
    rw [← inner_grad_eq_fderiv, real_inner_comm (z - q) (grad g q)]
    change g z - ⟪z - q, v⟫ = g z
    rw [horth, sub_zero]
  have hhq : h q = 0 := by simp [h, hgq]
  have hgz_le : |g z| ≤ (2 * η) * ‖z - q‖ := by
    have := hh_mvt q hqR z hzR
    rwa [hhz, hhq, sub_zero] at this
  -- Segment z + t • v for t ∈ [-T, T] with T = 2 * |g z| / ‖v‖^2 stays inside ball zbar R
  set T := 2 * |g z| / ‖v‖ ^ 2
  have hT_nn : 0 ≤ T := by positivity
  have hTv_le : T * ‖v‖ ≤ (8 * η / m₀) * ‖z - q‖ := by
    have heq : T * ‖v‖ = 2 * |g z| / ‖v‖ := by
      simp only [T]; field_simp [ne_of_gt hv_pos]
    rw [heq]
    calc 2 * |g z| / ‖v‖
        ≤ 2 * ((2 * η) * ‖z - q‖) / (m₀ / 2) := by
          apply div_le_div₀ (by positivity) (by linarith) (by positivity) hv_ge
      _ = (8 * η / m₀) * ‖z - q‖ := by field_simp [ne_of_gt hm₀]; ring
  have h8η_le_half : 8 * η / m₀ ≤ 1 / 2 := by
    have hη1 : η ≤ m₀ / 16 := min_le_left _ _
    rw [div_le_iff₀ hm₀]; linarith
  have h8η_le_eps : 8 * η / m₀ ≤ ε := by
    have hη2 : η ≤ ε * m₀ / 8 := min_le_right _ _
    rw [div_le_iff₀ hm₀]; linarith
  have hzq_lt : ‖z - q‖ < R / 2 := by
    rw [Metric.mem_ball, dist_eq_norm] at hq hz
    have htri : ‖z - q‖ ≤ ‖z - zbar‖ + ‖q - zbar‖ := by
      have heq : z - q = (z - zbar) - (q - zbar) := by abel
      rw [heq]; exact norm_sub_le _ _
    linarith
  have hseg_mem : ∀ t ∈ Set.Icc (-T) T, z + t • v ∈ Metric.ball zbar R := by
    intro t ⟨ht1, ht2⟩
    rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
    have habs : |t| ≤ T := abs_le.mpr ⟨ht1, ht2⟩
    have htv_norm : ‖t • v‖ ≤ R / 4 := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |t| * ‖v‖
          ≤ T * ‖v‖ := mul_le_mul_of_nonneg_right habs (le_of_lt hv_pos)
        _ ≤ (8 * η / m₀) * ‖z - q‖ := hTv_le
        _ ≤ (1 / 2) * (R / 2) :=
            mul_le_mul h8η_le_half (le_of_lt hzq_lt) (norm_nonneg _) (by positivity)
        _ = R / 4 := by ring
    have htri : ‖z + t • v - zbar‖ ≤ ‖z - zbar‖ + ‖t • v‖ := by
      have heq : z + t • v - zbar = (z - zbar) + t • v := by abel
      rw [heq]; exact norm_add_le _ _
    linarith
  -- Endpoints: g(z - T • v) ≤ 0 and g(z + T • v) ≥ 0
  have hfv : fderiv ℝ g q v = ‖v‖ ^ 2 := by
    rw [← inner_grad_eq_fderiv, real_inner_self_eq_norm_sq]
  have herr_bound : (2 * η) * (T * ‖v‖) ≤ |g z| := by
    have h1 : (2 * η) * (T * ‖v‖) = (4 * η / ‖v‖) * |g z| := by
      simp only [T]; field_simp [ne_of_gt hv_pos]; ring
    rw [h1]
    have h4η_le : 4 * η / ‖v‖ ≤ 1 := by
      have hη1 : η ≤ m₀ / 16 := min_le_left _ _
      rw [div_le_one hv_pos]; linarith
    exact mul_le_of_le_one_left (abs_nonneg _) h4η_le
  have hg_pos_end : 0 ≤ g (z + T • v) := by
    have hm := hh_mvt z hzR (z + T • v) (hseg_mem T ⟨by linarith, le_rfl⟩)
    have hdiff_h : h (z + T • v) - h z = g (z + T • v) - g z - 2 * |g z| := by
      simp only [h]
      have hlin : fderiv ℝ g q (z + T • v - q) - fderiv ℝ g q (z - q) = T * ‖v‖ ^ 2 := by
        rw [← map_sub]
        have heq : z + T • v - q - (z - q) = T • v := by abel
        rw [heq, map_smul, smul_eq_mul, hfv]
      have hTv2 : T * ‖v‖ ^ 2 = 2 * |g z| := by
        simp only [T]; field_simp [ne_of_gt hv_pos]
      linarith
    have hnorm_step : ‖z + T • v - z‖ = T * ‖v‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hT_nn]
    rw [hdiff_h, hnorm_step] at hm
    have hlow := (abs_le.mp (le_trans hm herr_bound)).1
    linarith [neg_abs_le (g z)]
  have hg_neg_end : g (z + (-T) • v) ≤ 0 := by
    have hm := hh_mvt z hzR (z + (-T) • v) (hseg_mem (-T) ⟨le_rfl, by linarith⟩)
    have hdiff_h : h (z + (-T) • v) - h z = g (z + (-T) • v) - g z + 2 * |g z| := by
      simp only [h]
      have hlin : fderiv ℝ g q (z + (-T) • v - q) - fderiv ℝ g q (z - q) = -(T * ‖v‖ ^ 2) := by
        rw [← map_sub]
        have heq : z + (-T) • v - q - (z - q) = (-T) • v := by abel
        rw [heq, map_smul, smul_eq_mul, hfv]; ring
      have hTv2 : T * ‖v‖ ^ 2 = 2 * |g z| := by
        simp only [T]; field_simp [ne_of_gt hv_pos]
      linarith
    have hnorm_step : ‖z + (-T) • v - z‖ = T * ‖v‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hT_nn]
    rw [hdiff_h, hnorm_step] at hm
    have hhigh := (abs_le.mp (le_trans hm herr_bound)).2
    linarith [le_abs_self (g z)]
  -- Apply 1D Intermediate Value Theorem on [-T, T]
  have hcont_φ : ContinuousOn (fun t : ℝ => g (z + t • v)) (Set.Icc (-T) T) := by
    intro t ht
    have hg_cont : ContinuousAt g (z + t • v) := (hballR _ (hseg_mem t ht)).1.continuousAt
    have hlin_cont : ContinuousAt (fun s : ℝ => z + s • v) t :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    exact (ContinuousAt.comp (f := fun s : ℝ => z + s • v) (g := g) hg_cont hlin_cont).continuousWithinAt
  have h0_mem : (0 : ℝ) ∈ (fun t : ℝ => g (z + t • v)) '' Set.Icc (-T) T :=
    intermediate_value_Icc (by linarith) hcont_φ ⟨hg_neg_end, hg_pos_end⟩
  obtain ⟨t₀, ht₀_mem, hgt₀⟩ := h0_mem
  refine ⟨z + t₀ • v, Metric.ball_subset_ball (min_le_left _ _) (hseg_mem t₀ ht₀_mem), hgt₀, ?_⟩
  have hnorm_zp : ‖z - (z + t₀ • v)‖ = |t₀| * ‖v‖ := by
    have heq : z - (z + t₀ • v) = (-t₀) • v := by rw [neg_smul]; abel
    rw [heq, norm_smul, Real.norm_eq_abs, abs_neg]
  rw [hnorm_zp]
  calc |t₀| * ‖v‖
      ≤ T * ‖v‖ := mul_le_mul_of_nonneg_right (abs_le.mpr ht₀_mem) (le_of_lt hv_pos)
    _ ≤ (8 * η / m₀) * ‖z - q‖ := hTv_le
    _ ≤ ε * ‖z - q‖ := mul_le_mul_of_nonneg_right h8η_le_eps (norm_nonneg _)

/-- **ecCRM Lemma 6** (`lemmanif`, Tangency limit to a `C¹` manifold):
If `M = {x | g x = 0}` with `ContDiffAt ℝ 1 g zbar`, `g zbar = 0`, `fderiv ℝ g zbar ≠ 0`,
and `q_k ∈ M`, `q_k → zbar`, `z_k → zbar`, `⟪z_k - q_k, grad g q_k⟫ = 0`, then
`dist(z_k, M) / ‖z_k - q_k‖ → 0`. -/
theorem c1_tangency_limit {g : E → ℝ} {zbar : E}
    (hg : ContDiffAt ℝ 1 g zbar) (hfne : fderiv ℝ g zbar ≠ 0)
    {q z : ℕ → E} (hqM : ∀ k, g (q k) = 0)
    (hq_tend : Tendsto q atTop (𝓝 zbar)) (hz_tend : Tendsto z atTop (𝓝 zbar))
    (horth : ∀ k, ⟪z k - q k, grad g (q k)⟫ = 0) :
    Tendsto (fun k => Metric.infDist (z k) {x : E | g x = 0} / ‖z k - q k‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, _, hunif⟩ := c1_tangency_uniform hg hfne zero_lt_one (half_pos hε)
  have hev_q : ∀ᶠ k in atTop, q k ∈ Metric.ball zbar δ :=
    hq_tend.eventually (Metric.ball_mem_nhds zbar hδ)
  have hev_z : ∀ᶠ k in atTop, z k ∈ Metric.ball zbar δ :=
    hz_tend.eventually (Metric.ball_mem_nhds zbar hδ)
  have hev := Filter.Eventually.and hev_q hev_z
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨N, fun k hk => ?_⟩
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (div_nonneg Metric.infDist_nonneg (norm_nonneg _))]
  by_cases h0 : ‖z k - q k‖ = 0
  · rw [h0, div_zero]; exact hε
  · have hpos : 0 < ‖z k - q k‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    obtain ⟨hkq, hkz⟩ := hN k hk
    obtain ⟨p, _, hgp, hzp⟩ := hunif (q k) hkq (hqM k) (z k) hkz (horth k)
    have hdist : Metric.infDist (z k) {x : E | g x = 0} ≤ ‖z k - p‖ := by
      rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hgp
    have hdiv : Metric.infDist (z k) {x : E | g x = 0} / ‖z k - q k‖ ≤ ε / 2 :=
      (div_le_iff₀ hpos).mpr (le_trans hdist hzp)
    linarith

/-- **Supporting hyperplane coincides with the `C¹` tangent hyperplane**:
If `IsC1BoundaryNear X zbar g` (`X` closed convex), then there exists `r₁ > 0` such that
for every `w ∈ Metric.ball zbar r₁` with `w ∉ X` and `q := P_X w ∈ Metric.ball zbar r₁`,
we have `g q = 0` and `∃ λ > 0, w - q = λ • grad g q` (so `projHyperplane X w` equals the
tangent hyperplane `{z | ⟪z - q, grad g q⟫ = 0}`). -/
theorem supporting_eq_tangent_near {X : Set E} {zbar : E} {g : E → ℝ}
    (hX_cl : IsClosed X) (hX_cvx : Convex ℝ X)
    (hc1 : IsC1BoundaryNear X zbar g) :
    ∃ r₁ > 0, (∀ x ∈ Metric.ball zbar r₁, x ∈ X ↔ g x ≤ 0) ∧
      ∀ w ∈ Metric.ball zbar r₁, w ∉ X →
        let q := metricProj X w
        q ∈ Metric.ball zbar r₁ ∧ g q = 0 ∧
        ∃ lam : ℝ, 0 < lam ∧ w - q = lam • grad g q := by
  obtain ⟨r₀, hr₀, hsub⟩ := hc1.sublevel_near
  set m₀ := ‖fderiv ℝ g zbar‖
  have hm₀ : 0 < m₀ := norm_pos_iff.mpr hc1.fderiv_ne_zero
  obtain ⟨r₂, hr₂, hball₂⟩ := contDiffAt_one_ball_fderiv_bound hc1.contDiff (half_pos hm₀)
  set r₁ := min r₀ r₂
  have hr₁ : 0 < r₁ := lt_min hr₀ hr₂
  have hsub₁ : ∀ x ∈ Metric.ball zbar r₁, x ∈ X ↔ g x ≤ 0 := fun x hx =>
    hsub x (Metric.ball_subset_ball (min_le_left _ _) hx)
  have hzX : zbar ∈ X := (hsub₁ zbar (Metric.mem_ball_self hr₁)).mpr (le_of_eq hc1.zero_at)
  have hX_ne : X.Nonempty := ⟨zbar, hzX⟩
  refine ⟨r₁, hr₁, hsub₁, fun w hw hwX => ?_⟩
  set q := metricProj X w
  have hqX : q ∈ X := metricProj_mem hX_ne hX_cl hX_cvx w
  have hq_ball : q ∈ Metric.ball zbar r₁ := by
    rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
    exact lt_of_le_of_lt (metricProj_norm_sub_le hX_ne hX_cl hX_cvx w hzX) hw
  have hq_deriv : HasFDerivAt g (fderiv ℝ g q) q :=
    (hball₂ q (Metric.ball_subset_ball (min_le_right _ _) hq_ball)).1
  have hq_cont : ContinuousAt g q := hq_deriv.continuousAt
  have hne_wq : w - q ≠ 0 := fun h0 => hwX ((sub_eq_zero.mp h0).symm ▸ hqX)
  -- Step 1: g q = 0 (cannot have g q < 0 since w ∉ X and q = P_X w)
  have hgq_le : g q ≤ 0 := (hsub₁ q hq_ball).mp hqX
  have hgq0 : g q = 0 := by
    by_contra hne0
    have hgq_lt : g q < 0 := lt_of_le_of_ne hgq_le hne0
    have hev_neg : ∀ᶠ x in 𝓝 q, g x < 0 := hq_cont.tendsto.eventually (Iio_mem_nhds hgq_lt)
    have hev_ball : ∀ᶠ x in 𝓝 q, x ∈ Metric.ball zbar r₁ :=
      Metric.isOpen_ball.mem_nhds hq_ball
    have hev_comb := Filter.Eventually.and hev_neg hev_ball
    have hpath : Tendsto (fun t : ℝ => q + t • (w - q)) (𝓝 0) (𝓝 q) := by
      have hcont : Continuous (fun t : ℝ => q + t • (w - q)) :=
        continuous_const.add (continuous_id.smul continuous_const)
      simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto
    have hev_t := hpath.eventually hev_comb
    rw [Metric.eventually_nhds_iff] at hev_t
    obtain ⟨δ, hδ, ht_prop⟩ := hev_t
    set t := δ / 2
    have ht_pos : 0 < t := half_pos hδ
    have ht_small : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; simp only [t]; linarith
    obtain ⟨hgt_neg, hpt_ball⟩ := ht_prop ht_small
    have hptX : q + t • (w - q) ∈ X := (hsub₁ _ hpt_ball).mpr (le_of_lt hgt_neg)
    have hvar := metricProj_inner_le_zero hX_ne hX_cl hX_cvx w (q + t • (w - q)) hptX
    have heq : q + t • (w - q) - q = t • (w - q) := by abel
    change ⟪w - q, q + t • (w - q) - q⟫ ≤ 0 at hvar
    rw [heq, inner_smul_right, real_inner_self_eq_norm_sq] at hvar
    have hpos : 0 < t * ‖w - q‖ ^ 2 := mul_pos ht_pos (sq_pos_of_pos (norm_pos_iff.mpr hne_wq))
    linarith
  -- Step 2: grad g q ≠ 0
  set n := grad g q
  have hn_ne : n ≠ 0 := by
    intro h0
    have hfd0 : fderiv ℝ g q = 0 := by
      have hng : ‖fderiv ℝ g q‖ = 0 := by
        rw [← norm_grad_eq_norm_fderiv]
        change ‖n‖ = 0
        rw [h0, norm_zero]
      exact norm_eq_zero.mp hng
    have hbound := (hball₂ q (Metric.ball_subset_ball (min_le_right _ _) hq_ball)).2
    rw [hfd0, zero_sub, norm_neg] at hbound
    linarith
  have hn_sq_pos : 0 < ‖n‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hn_ne)
  -- Step 3: For every v with ⟪n, v⟫ < 0, we have ⟪w - q, v⟫ ≤ 0
  have hcone : ∀ v : E, ⟪n, v⟫ < 0 → ⟪w - q, v⟫ ≤ 0 := by
    intro v hv_neg
    have hfd_neg : fderiv ℝ g q v < 0 := by rwa [← inner_grad_eq_fderiv]
    have hv_ne : v ≠ 0 := by
      intro h0; rw [h0, inner_zero_right] at hv_neg; exact lt_irrefl 0 hv_neg
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    have hlittle := hq_deriv.isLittleO
    have hc_pos : 0 < (-fderiv ℝ g q v) / (2 * ‖v‖) :=
      div_pos (neg_pos.mpr hfd_neg) (mul_pos two_pos hv_pos)
    have hev_o := hlittle.bound hc_pos
    have hpath : Tendsto (fun t : ℝ => q + t • v) (𝓝 0) (𝓝 q) := by
      have hcont : Continuous (fun t : ℝ => q + t • v) :=
        continuous_const.add (continuous_id.smul continuous_const)
      simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto
    have hev_comb := Filter.Eventually.and hev_o (Metric.isOpen_ball.mem_nhds hq_ball)
    have hev_t := hpath.eventually hev_comb
    rw [Metric.eventually_nhds_iff] at hev_t
    obtain ⟨δ, hδ, ht_prop⟩ := hev_t
    set t := δ / 2
    have ht_pos : 0 < t := half_pos hδ
    have ht_small : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; simp only [t]; linarith
    obtain ⟨ho_t, hball_t⟩ := ht_prop ht_small
    simp only [add_sub_cancel_left, hgq0, sub_zero, map_smul, smul_eq_mul,
      Real.norm_eq_abs, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)] at ho_t
    have hgt_le : g (q + t • v) ≤ 0 := by
      have h1 : (-fderiv ℝ g q v) / (2 * ‖v‖) * (t * ‖v‖) = -(t * fderiv ℝ g q v) / 2 := by
        field_simp [ne_of_gt hv_pos]
      rw [h1] at ho_t
      have hhigh := (abs_le.mp ho_t).2
      have hneg_prod : t * fderiv ℝ g q v < 0 := mul_neg_of_pos_of_neg ht_pos hfd_neg
      linarith
    have hptX : q + t • v ∈ X := (hsub₁ _ hball_t).mpr hgt_le
    have hvar := metricProj_inner_le_zero hX_ne hX_cl hX_cvx w (q + t • v) hptX
    change ⟪w - q, q + t • v - q⟫ ≤ 0 at hvar
    rw [add_sub_cancel_left, inner_smul_right] at hvar
    nlinarith
  -- Step 4: Orthogonal decomposition w - q = lam • n + u gives u = 0 and lam > 0
  set lam := ⟪w - q, n⟫ / ‖n‖ ^ 2
  set u := (w - q) - lam • n
  have hun : ⟪n, u⟫ = 0 := by
    rw [show u = (w - q) - lam • n from rfl, inner_sub_right n (w - q) (lam • n),
      inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm (w - q) n]
    simp only [lam]
    rw [div_mul_cancel₀ _ (ne_of_gt hn_sq_pos), sub_self]
  have hu0 : u = 0 := by
    by_contra hu_ne
    have hu_sq_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
    set ε := ‖u‖ ^ 2 / (2 * (|lam| * ‖n‖ ^ 2 + 1))
    have hε_pos : 0 < ε := div_pos hu_sq_pos (by positivity)
    have htest_neg : ⟪n, u - ε • n⟫ < 0 := by
      rw [inner_sub_right n u (ε • n), hun, zero_sub, inner_smul_right, real_inner_self_eq_norm_sq]
      nlinarith
    have hle := hcone (u - ε • n) htest_neg
    have hdecomp : w - q = lam • n + u := by simp only [u]; abel
    have hpart1 : ⟪lam • n, u - ε • n⟫ = -(ε * (lam * ‖n‖ ^ 2)) := by
      rw [inner_sub_right (lam • n) u (ε • n), inner_smul_left, inner_smul_left,
        inner_smul_right, hun, real_inner_self_eq_norm_sq]
      simp only [conj_trivial]; ring
    have hpart2 : ⟪u, u - ε • n⟫ = ‖u‖ ^ 2 := by
      rw [inner_sub_right u u (ε • n), inner_smul_right, real_inner_comm n u, hun,
        real_inner_self_eq_norm_sq]
      ring
    rw [hdecomp, inner_add_left, hpart1, hpart2] at hle
    have hbound_eps : ε * (|lam| * ‖n‖ ^ 2) < ‖u‖ ^ 2 := by
      simp only [ε]
      have hden : 0 < 2 * (|lam| * ‖n‖ ^ 2 + 1) := by positivity
      rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
      nlinarith [mul_nonneg (abs_nonneg lam) (le_of_lt hn_sq_pos)]
    have hlam_bound : ε * (lam * ‖n‖ ^ 2) ≤ ε * (|lam| * ‖n‖ ^ 2) := by
      have : lam ≤ |lam| := le_abs_self lam
      nlinarith [mul_nonneg (le_of_lt hε_pos) (le_of_lt hn_sq_pos)]
    linarith
  have hwq_eq : w - q = lam • n := sub_eq_zero.mp hu0
  have hlam_nn : 0 ≤ lam := by
    have hneg_n : ⟪n, -n⟫ < 0 := by
      rw [inner_neg_right, real_inner_self_eq_norm_sq]; linarith
    have hle := hcone (-n) hneg_n
    rw [hwq_eq, inner_smul_left, inner_neg_right, real_inner_self_eq_norm_sq] at hle
    simp only [conj_trivial] at hle
    nlinarith
  have hlam_pos : 0 < lam := by
    rcases eq_or_lt_of_le hlam_nn with h0 | hpos
    · rw [← h0, zero_smul] at hwq_eq; exact absurd hwq_eq hne_wq
    · exact hpos
  exact ⟨hq_ball, hgq0, lam, hlam_pos, hwq_eq⟩

/-! ### Lemma 7 and Superlinear Convergence Theorems 3 & 4 -/

/-- **Uniform form of ecCRM Lemma 7** (`lem:PCRM-superlinear-ecCRM`):
Under Slater interiority `(interior (X ∩ Y)).Nonempty` and regular `C¹` boundaries
`IsC1BoundaryNear X zbar gX`, `IsC1BoundaryNear Y zbar gY`, for every `ε > 0` there exists
`δ > 0` such that every strictly centralized `w ∈ Metric.ball zbar δ` satisfies
`dist(PCRM(w), X ∩ Y) ≤ ε * dist(w, X ∩ Y)`. -/
theorem pcrm_superlinear_uniform {X Y : Set E} {zbar : E} {gX gY : E → ℝ}
    (hX_cl : IsClosed X) (hX_cvx : Convex ℝ X)
    (hY_cl : IsClosed Y) (hY_cvx : Convex ℝ Y)
    (hint : (interior (X ∩ Y)).Nonempty)
    (hc1X : IsC1BoundaryNear X zbar gX)
    (hc1Y : IsC1BoundaryNear Y zbar gY) :
    ∀ ε > 0, ∃ δ > 0, ∀ w ∈ Metric.ball zbar δ, IsStrictlyCentralized X Y w →
      Metric.infDist (pcrmOp X Y w) (X ∩ Y) ≤ ε * Metric.infDist w (X ∩ Y) := by
  obtain ⟨rX, hrX, hsubX, htanX⟩ := supporting_eq_tangent_near hX_cl hX_cvx hc1X
  obtain ⟨rY, hrY, hsubY, htanY⟩ := supporting_eq_tangent_near hY_cl hY_cvx hc1Y
  have hzS : zbar ∈ X ∩ Y :=
    ⟨(hsubX zbar (Metric.mem_ball_self hrX)).mpr (le_of_eq hc1X.zero_at),
     (hsubY zbar (Metric.mem_ball_self hrY)).mpr (le_of_eq hc1Y.zero_at)⟩
  have hS_ne : (X ∩ Y).Nonempty := ⟨zbar, hzS⟩
  have hX_ne : X.Nonempty := ⟨zbar, hzS.1⟩
  have hY_ne : Y.Nonempty := ⟨zbar, hzS.2⟩
  set r₀ := min rX rY
  have hr₀ : 0 < r₀ := lt_min hrX hrY
  obtain ⟨ω, hω0, _, hEB⟩ :=
    slater_localErrorBound hX_cl hX_cvx hY_cl hY_cvx hint zbar hr₀
  intro ε hε
  obtain ⟨δX, hδX0, hδX_lt, hunifX⟩ :=
    c1_tangency_uniform hc1X.contDiff hc1X.fderiv_ne_zero hr₀ (mul_pos hω0 hε)
  obtain ⟨δY, hδY0, hδY_lt, hunifY⟩ :=
    c1_tangency_uniform hc1Y.contDiff hc1Y.fderiv_ne_zero hr₀ (mul_pos hω0 hε)
  set δ := min δX δY
  have hδ0 : 0 < δ := lt_min hδX0 hδY0
  have hδ_lt_r₀ : δ < r₀ := lt_of_le_of_lt (min_le_left _ _) hδX_lt
  refine ⟨δ, hδ0, fun w hw hstrict => ?_⟩
  set c := pcrmOp X Y w
  obtain ⟨hwX, hwY, hc_HH, hc_eq_HH⟩ :=
    pcrmOp_eq_proj_hyperplanes_of_strict hX_cl hX_cvx hY_cl hY_cvx hS_ne hstrict
  have hc_eq_SS : c = metricProj (projHalfspace X w ∩ projHalfspace Y w) w :=
    (pcrmOp_eq_proj_halfspaces hX_cl hX_cvx hY_cl hY_cvx hS_ne hstrict.isCentralized).1
  have hz_SS : zbar ∈ projHalfspace X w ∩ projHalfspace Y w :=
    ⟨subset_projHalfspace hX_ne hX_cl hX_cvx w hzS.1,
     subset_projHalfspace hY_ne hY_cl hY_cvx w hzS.2⟩
  -- c stays inside Metric.ball zbar δ ⊆ Metric.ball zbar r₀:
  have hc_ball : c ∈ Metric.ball zbar δ := by
    rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
    rw [hc_eq_SS]
    exact lt_of_le_of_lt
      (metricProj_norm_sub_le ⟨zbar, hz_SS⟩
        ((isClosed_projHalfspace X w).inter (isClosed_projHalfspace Y w))
        ((convex_projHalfspace X w).inter (convex_projHalfspace Y w)) w hz_SS) hw
  have hwc_le_d : ‖w - c‖ ≤ Metric.infDist w (X ∩ Y) := by
    have hsub_SS : X ∩ Y ⊆ projHalfspace X w ∩ projHalfspace Y w :=
      fun s hs => ⟨subset_projHalfspace hX_ne hX_cl hX_cvx w hs.1,
        subset_projHalfspace hY_ne hY_cl hY_cvx w hs.2⟩
    have h1 : ‖w - c‖ = Metric.infDist w (projHalfspace X w ∩ projHalfspace Y w) := by
      rw [hc_eq_SS]
      exact metricProj_norm_eq_infDist ⟨zbar, hz_SS⟩
        ((isClosed_projHalfspace X w).inter (isClosed_projHalfspace Y w))
        ((convex_projHalfspace X w).inter (convex_projHalfspace Y w)) w
    rw [h1]
    exact Metric.infDist_le_infDist_of_subset hsub_SS hS_ne
  -- Bound dist(c, X) ≤ (ω * ε) * dist(w, S)
  have hdcX : Metric.infDist c X ≤ (ω * ε) * Metric.infDist w (X ∩ Y) := by
    have hw_rX : w ∈ Metric.ball zbar rX :=
      Metric.ball_subset_ball (le_trans (le_of_lt hδ_lt_r₀) (min_le_left _ _)) hw
    obtain ⟨_, hqX0, lamX, hlamX, htan_eqX⟩ := htanX w hw_rX hwX
    have hqX_ball : metricProj X w ∈ Metric.ball zbar δX := by
      rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
      exact lt_of_le_of_lt (metricProj_norm_sub_le hX_ne hX_cl hX_cvx w hzS.1)
        (lt_of_lt_of_le hw (min_le_left _ _))
    have hc_orthX : ⟪c - metricProj X w, grad gX (metricProj X w)⟫ = 0 := by
      have h1 : ⟪c - metricProj X w, w - metricProj X w⟫ = 0 := hc_HH.1
      rw [htan_eqX, inner_smul_right] at h1
      exact (mul_eq_zero.mp h1).resolve_left (ne_of_gt hlamX)
    obtain ⟨pX, hpX_ball, hgpX0, hcpX⟩ :=
      hunifX (metricProj X w) hqX_ball hqX0 c
        (Metric.ball_subset_ball (min_le_left _ _) hc_ball) hc_orthX
    have hpX_mem : pX ∈ X :=
      (hsubX pX (Metric.ball_subset_ball (min_le_left _ _) hpX_ball)).mpr (le_of_eq hgpX0)
    have hdist_le : Metric.infDist c X ≤ ‖c - pX‖ := by
      rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hpX_mem
    have hcqX_le : ‖c - metricProj X w‖ ≤ ‖w - c‖ := by
      have hinner : ⟪w - metricProj X w, c - metricProj X w⟫ ≤ 0 := by
        rw [real_inner_comm]; exact le_of_eq hc_HH.1
      have hsq := norm_sub_sq_ge_of_inner_le_zero hinner
      rw [norm_sub_rev (metricProj X w) c] at hsq
      nlinarith [sq_nonneg ‖w - metricProj X w‖, norm_nonneg (c - metricProj X w), norm_nonneg (w - c)]
    calc Metric.infDist c X
        ≤ ‖c - pX‖ := hdist_le
      _ ≤ (ω * ε) * ‖c - metricProj X w‖ := hcpX
      _ ≤ (ω * ε) * ‖w - c‖ := mul_le_mul_of_nonneg_left hcqX_le (by positivity)
      _ ≤ (ω * ε) * Metric.infDist w (X ∩ Y) := mul_le_mul_of_nonneg_left hwc_le_d (by positivity)
  -- Bound dist(c, Y) ≤ (ω * ε) * dist(w, S) symmetrically
  have hdcY : Metric.infDist c Y ≤ (ω * ε) * Metric.infDist w (X ∩ Y) := by
    have hw_rY : w ∈ Metric.ball zbar rY :=
      Metric.ball_subset_ball (le_trans (le_of_lt hδ_lt_r₀) (min_le_right _ _)) hw
    obtain ⟨_, hqY0, lamY, hlamY, htan_eqY⟩ := htanY w hw_rY hwY
    have hqY_ball : metricProj Y w ∈ Metric.ball zbar δY := by
      rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
      exact lt_of_le_of_lt (metricProj_norm_sub_le hY_ne hY_cl hY_cvx w hzS.2)
        (lt_of_lt_of_le hw (min_le_right _ _))
    have hc_orthY : ⟪c - metricProj Y w, grad gY (metricProj Y w)⟫ = 0 := by
      have h1 : ⟪c - metricProj Y w, w - metricProj Y w⟫ = 0 := hc_HH.2
      rw [htan_eqY, inner_smul_right] at h1
      exact (mul_eq_zero.mp h1).resolve_left (ne_of_gt hlamY)
    obtain ⟨pY, hpY_ball, hgpY0, hcpY⟩ :=
      hunifY (metricProj Y w) hqY_ball hqY0 c
        (Metric.ball_subset_ball (min_le_right _ _) hc_ball) hc_orthY
    have hpY_mem : pY ∈ Y :=
      (hsubY pY (Metric.ball_subset_ball (min_le_right _ _) hpY_ball)).mpr (le_of_eq hgpY0)
    have hdist_le : Metric.infDist c Y ≤ ‖c - pY‖ := by
      rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hpY_mem
    have hcqY_le : ‖c - metricProj Y w‖ ≤ ‖w - c‖ := by
      have hinner : ⟪w - metricProj Y w, c - metricProj Y w⟫ ≤ 0 := by
        rw [real_inner_comm]; exact le_of_eq hc_HH.2
      have hsq := norm_sub_sq_ge_of_inner_le_zero hinner
      rw [norm_sub_rev (metricProj Y w) c] at hsq
      nlinarith [sq_nonneg ‖w - metricProj Y w‖, norm_nonneg (c - metricProj Y w), norm_nonneg (w - c)]
    calc Metric.infDist c Y
        ≤ ‖c - pY‖ := hdist_le
      _ ≤ (ω * ε) * ‖c - metricProj Y w‖ := hcpY
      _ ≤ (ω * ε) * ‖w - c‖ := mul_le_mul_of_nonneg_left hcqY_le (by positivity)
      _ ≤ (ω * ε) * Metric.infDist w (X ∩ Y) := mul_le_mul_of_nonneg_left hwc_le_d (by positivity)
  -- Apply local error bound on c ∈ ball zbar r₀:
  have hEB_c := hEB c (Metric.ball_subset_ball (le_of_lt hδ_lt_r₀) hc_ball)
  have hgap_c : maxGap X Y c ≤ (ω * ε) * Metric.infDist w (X ∩ Y) := max_le hdcX hdcY
  have hmul_le : ω * Metric.infDist c (X ∩ Y) ≤ ω * (ε * Metric.infDist w (X ∩ Y)) := by
    calc ω * Metric.infDist c (X ∩ Y)
        ≤ maxGap X Y c := hEB_c
      _ ≤ (ω * ε) * Metric.infDist w (X ∩ Y) := hgap_c
      _ = ω * (ε * Metric.infDist w (X ∩ Y)) := by ring
  exact le_of_mul_le_mul_left hmul_le hω0

/-- **ecCRM Lemma 7** (`lem:PCRM-superlinear-ecCRM`, sequential form):
For any sequence `w_k → zbar` of strictly centralized points under Assumption 2,
`dist(PCRM(w_k), S) / dist(w_k, S) → 0`. -/
theorem pcrm_superlinear_seq {X Y : Set E} {zbar : E} {gX gY : E → ℝ}
    (hX_cl : IsClosed X) (hX_cvx : Convex ℝ X)
    (hY_cl : IsClosed Y) (hY_cvx : Convex ℝ Y)
    (hint : (interior (X ∩ Y)).Nonempty)
    (hc1X : IsC1BoundaryNear X zbar gX)
    (hc1Y : IsC1BoundaryNear Y zbar gY)
    {w : ℕ → E} (hstrict : ∀ k, IsStrictlyCentralized X Y (w k))
    (hw_tend : Tendsto w atTop (𝓝 zbar)) :
    Tendsto (fun k => Metric.infDist (pcrmOp X Y (w k)) (X ∩ Y) /
      Metric.infDist (w k) (X ∩ Y)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hunif⟩ :=
    pcrm_superlinear_uniform hX_cl hX_cvx hY_cl hY_cvx hint hc1X hc1Y (ε / 2) (half_pos hε)
  have hev := hw_tend.eventually (Metric.ball_mem_nhds zbar hδ)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨N, fun k hk => ?_⟩
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (div_nonneg Metric.infDist_nonneg Metric.infDist_nonneg)]
  by_cases h0 : Metric.infDist (w k) (X ∩ Y) = 0
  · rw [h0, div_zero]; exact hε
  · have hpos : 0 < Metric.infDist (w k) (X ∩ Y) :=
      lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm h0)
    have hdiv : Metric.infDist (pcrmOp X Y (w k)) (X ∩ Y) / Metric.infDist (w k) (X ∩ Y) ≤ ε / 2 :=
      (div_le_iff₀ hpos).mpr (hunif (w k) (hN k hk) (hstrict k))
    linarith

/-- **ecCRM Theorem 3** (`thm:ecCRM-superlinear-T`, Superlinear by `Im(T) ⊆ P_Y(X)`):
If `T` is admissible with `Set.range T ⊆ metricProj Y '' X`, `(α_k) ⊂ (0, 1)` is arbitrary,
`z_k → zbar`, and Assumption 2 holds at `zbar`, then both `(dist(z_k, S))` and `(z_k)` converge
superlinearly. -/
theorem ecCRM_superlinear_of_range_subset [FiniteDimensional ℝ E] {X Y : Set E}
    {zbar : E} {gX gY : E → ℝ}
    (hX_cl : IsClosed X) (hX_cvx : Convex ℝ X)
    (hY_cl : IsClosed Y) (hY_cvx : Convex ℝ Y)
    (hint : (interior (X ∩ Y)).Nonempty)
    (hc1X : IsC1BoundaryNear X zbar gX)
    (hc1Y : IsC1BoundaryNear Y zbar gY)
    {T : E → E} (hT : IsAdmissible X Y T) (hT_range : Set.range T ⊆ metricProj Y '' X)
    {α : ℕ → ℝ} (hα : ∀ k, 0 < α k ∧ α k < 1) (z₀ : E)
    (htend : Tendsto (ecCRMSeq X Y T α z₀) atTop (𝓝 zbar)) :
    (∀ ε > 0, ∀ᶠ k in atTop,
      Metric.infDist (ecCRMSeq X Y T α z₀ (k + 1)) (X ∩ Y) ≤
        ε * Metric.infDist (ecCRMSeq X Y T α z₀ k) (X ∩ Y)) ∧
    Tendsto (fun k => Metric.infDist (ecCRMSeq X Y T α z₀ (k + 1)) (X ∩ Y) /
      Metric.infDist (ecCRMSeq X Y T α z₀ k) (X ∩ Y)) atTop (𝓝 0) ∧
    (∀ ε > 0, ∀ᶠ k in atTop,
      ‖ecCRMSeq X Y T α z₀ (k + 1) - zbar‖ ≤ ε * ‖ecCRMSeq X Y T α z₀ k - zbar‖) ∧
    Tendsto (fun k => ‖ecCRMSeq X Y T α z₀ (k + 1) - zbar‖ /
      ‖ecCRMSeq X Y T α z₀ k - zbar‖) atTop (𝓝 0) := by
  set z := ecCRMSeq X Y T α z₀
  obtain ⟨rX, hrX, hsubX⟩ := hc1X.sublevel_near
  obtain ⟨rY, hrY, hsubY⟩ := hc1Y.sublevel_near
  have hzS : zbar ∈ X ∩ Y :=
    ⟨(hsubX zbar (Metric.mem_ball_self hrX)).mpr (le_of_eq hc1X.zero_at),
     (hsubY zbar (Metric.mem_ball_self hrY)).mpr (le_of_eq hc1Y.zero_at)⟩
  have hS_ne : (X ∩ Y).Nonempty := ⟨zbar, hzS⟩
  have hX_ne : X.Nonempty := ⟨zbar, hzS.1⟩
  have hsup_dist : ∀ ε > 0, ∀ᶠ k in atTop,
      Metric.infDist (z (k + 1)) (X ∩ Y) ≤ ε * Metric.infDist (z k) (X ∩ Y) := by
    intro ε hε
    obtain ⟨δ, hδ, hunif⟩ :=
      pcrm_superlinear_uniform hX_cl hX_cvx hY_cl hY_cvx hint hc1X hc1Y ε hε
    have hev := htend.eventually (Metric.ball_mem_nhds zbar hδ)
    filter_upwards [hev] with k hk_ball
    set wk := centralizerOp X T (α k) (z k)
    have hwk_ball : wk ∈ Metric.ball zbar δ := by
      rw [dist_eq_norm] at hk_ball
      rw [Metric.mem_ball, dist_eq_norm]
      exact lt_of_le_of_lt
        (centralizerOp_norm_sub_le hX_cl hX_cvx hT (le_of_lt (hα k).1) (le_of_lt (hα k).2) hzS (z k)).2
        hk_ball
    by_cases hTzS : T (z k) ∈ X ∩ Y
    · -- T(z_k) ∈ S implies wk = T(z_k) ∈ S and z_{k+1} = T(z_k) ∈ S!
      have hPX_eq : metricProj X (T (z k)) = T (z k) := metricProj_eq_self hX_cl hX_cvx hTzS.1
      have hwk_eq : wk = T (z k) := by
        simp only [wk, centralizerOp, hPX_eq, ← add_smul]; ring_nf; exact one_smul ℝ _
      have hz1_mem : z (k + 1) ∈ X ∩ Y := by
        change pcrmOp X Y wk ∈ X ∩ Y
        rw [hwk_eq, (pcrmOp_of_mem_right (X := X) hY_cl hY_cvx hTzS.2).2, hPX_eq]
        exact hTzS
      rw [Metric.infDist_zero_of_mem hz1_mem]
      exact mul_nonneg (le_of_lt hε) Metric.infDist_nonneg
    · -- T(z_k) ∈ P_Y(X) \ S implies wk is strictly centralized by Lemma 1 (iii)!
      have hstrict : IsStrictlyCentralized X Y wk :=
        (centralized_interp hX_ne hX_cl hX_cvx hY_cl hY_cvx (hT.1 (z k)) (hα k).1 (hα k).2).2.2
          (hT_range (Set.mem_range_self (z k))) hTzS
      have hstep := hunif wk hwk_ball hstrict
      have hdwk : Metric.infDist wk (X ∩ Y) ≤ Metric.infDist (z k) (X ∩ Y) :=
        infDist_centralizerOp_le hX_cl hX_cvx hY_cl hY_cvx hS_ne hT
          (le_of_lt (hα k).1) (le_of_lt (hα k).2) (z k)
      exact le_trans hstep (mul_le_mul_of_nonneg_left hdwk (le_of_lt hε))
  have hdist_quot : Tendsto (fun k => Metric.infDist (z (k + 1)) (X ∩ Y) /
      Metric.infDist (z k) (X ∩ Y)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hev := hsup_dist (ε / 2) (half_pos hε)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    refine ⟨N, fun k hk => ?_⟩
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (div_nonneg Metric.infDist_nonneg Metric.infDist_nonneg)]
    by_cases h0 : Metric.infDist (z k) (X ∩ Y) = 0
    · rw [h0, div_zero]; exact hε
    · have hpos : 0 < Metric.infDist (z k) (X ∩ Y) :=
        lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm h0)
      have hdiv : Metric.infDist (z (k + 1)) (X ∩ Y) / Metric.infDist (z k) (X ∩ Y) ≤ ε / 2 :=
        (div_le_iff₀ hpos).mpr (hN k hk)
      linarith
  have hfejer : IsFejerMonotone (X ∩ Y) z :=
    (ecCRM_global_convergence hX_cl hX_cvx hY_cl hY_cvx hS_ne hT hα z₀).1
  obtain ⟨zbar', _, htend', hsup_iter', hquot_iter'⟩ :=
    hfejer.superlinear_of_superlinear_dist hS_ne (hX_cl.inter hY_cl) (hX_cvx.inter hY_cvx) hsup_dist
  have hzeq : zbar' = zbar := tendsto_nhds_unique htend' htend
  rw [hzeq] at hsup_iter' hquot_iter'
  exact ⟨hsup_dist, hdist_quot, hsup_iter', hquot_iter'⟩

/-- **ecCRM Theorem 4** (`thm:ecCRM-superlinear-alpha`, Superlinear by vanishing step sizes):
For ANY admissible operator `T` and vanishing step sizes `(α_k) ⊂ (0, 1)` with `α_k → 0`,
if `z_k → zbar` and Assumption 2 holds at `zbar`, then both `(dist(z_k, S))` and `(z_k)`
converge superlinearly. -/
theorem ecCRM_superlinear_of_vanishing_alpha [FiniteDimensional ℝ E] {X Y : Set E}
    {zbar : E} {gX gY : E → ℝ}
    (hX_cl : IsClosed X) (hX_cvx : Convex ℝ X)
    (hY_cl : IsClosed Y) (hY_cvx : Convex ℝ Y)
    (hint : (interior (X ∩ Y)).Nonempty)
    (hc1X : IsC1BoundaryNear X zbar gX)
    (hc1Y : IsC1BoundaryNear Y zbar gY)
    {T : E → E} (hT : IsAdmissible X Y T)
    {α : ℕ → ℝ} (hα : ∀ k, 0 < α k ∧ α k < 1) (hα_zero : Tendsto α atTop (𝓝 0))
    (z₀ : E) (htend : Tendsto (ecCRMSeq X Y T α z₀) atTop (𝓝 zbar)) :
    (∀ ε > 0, ∀ᶠ k in atTop,
      Metric.infDist (ecCRMSeq X Y T α z₀ (k + 1)) (X ∩ Y) ≤
        ε * Metric.infDist (ecCRMSeq X Y T α z₀ k) (X ∩ Y)) ∧
    Tendsto (fun k => Metric.infDist (ecCRMSeq X Y T α z₀ (k + 1)) (X ∩ Y) /
      Metric.infDist (ecCRMSeq X Y T α z₀ k) (X ∩ Y)) atTop (𝓝 0) ∧
    (∀ ε > 0, ∀ᶠ k in atTop,
      ‖ecCRMSeq X Y T α z₀ (k + 1) - zbar‖ ≤ ε * ‖ecCRMSeq X Y T α z₀ k - zbar‖) ∧
    Tendsto (fun k => ‖ecCRMSeq X Y T α z₀ (k + 1) - zbar‖ /
      ‖ecCRMSeq X Y T α z₀ k - zbar‖) atTop (𝓝 0) := by
  set z := ecCRMSeq X Y T α z₀
  obtain ⟨rX, hrX, hsubX⟩ := hc1X.sublevel_near
  obtain ⟨rY, hrY, hsubY⟩ := hc1Y.sublevel_near
  have hzS : zbar ∈ X ∩ Y :=
    ⟨(hsubX zbar (Metric.mem_ball_self hrX)).mpr (le_of_eq hc1X.zero_at),
     (hsubY zbar (Metric.mem_ball_self hrY)).mpr (le_of_eq hc1Y.zero_at)⟩
  have hS_ne : (X ∩ Y).Nonempty := ⟨zbar, hzS⟩
  -- Local error bound from Slater interiority:
  obtain ⟨ω, hω0, hω1, hEB_raw⟩ :=
    slater_localErrorBound hX_cl hX_cvx hY_cl hY_cvx hint zbar zero_lt_one
  have heb : HasLocalErrorBound X Y zbar ω 1 := ⟨hzS, hω0, hω1, zero_lt_one, hEB_raw⟩
  set β := ebBeta ω
  have hβ0 : 0 < β := ebBeta_pos hω0 hω1
  have hβ1 : β < 1 := ebBeta_lt_one hω0 hω1
  have hsup_dist : ∀ ε > 0, ∀ᶠ k in atTop,
      Metric.infDist (z (k + 1)) (X ∩ Y) ≤ ε * Metric.infDist (z k) (X ∩ Y) := by
    intro ε hε
    obtain ⟨δ, hδ, hunif⟩ :=
      pcrm_superlinear_uniform hX_cl hX_cvx hY_cl hY_cvx hint hc1X hc1Y ε hε
    have hev_ball : ∀ᶠ k in atTop, z k ∈ Metric.ball zbar (min δ 1) :=
      htend.eventually (Metric.ball_mem_nhds zbar (lt_min hδ zero_lt_one))
    have hev_α : ∀ᶠ k in atTop, α k < ε * (1 - β) / β :=
      hα_zero.eventually (Iio_mem_nhds (by positivity))
    filter_upwards [hev_ball, hev_α] with k hk_ball hk_α
    set wk := centralizerOp X T (α k) (z k)
    by_cases hstrict : IsStrictlyCentralized X Y wk
    · -- Case 1: w_k is strictly centralized → uniform Lemma 7!
      have hwk_ball : wk ∈ Metric.ball zbar δ := by
        have hkδ : z k ∈ Metric.ball zbar δ := Metric.ball_subset_ball (min_le_left _ _) hk_ball
        rw [Metric.mem_ball, dist_eq_norm] at hkδ ⊢
        exact lt_of_le_of_lt
          (centralizerOp_norm_sub_le hX_cl hX_cvx hT (le_of_lt (hα k).1) (le_of_lt (hα k).2) hzS (z k)).2
          hkδ
      have hstep := hunif wk hwk_ball hstrict
      have hdwk : Metric.infDist wk (X ∩ Y) ≤ Metric.infDist (z k) (X ∩ Y) :=
        infDist_centralizerOp_le hX_cl hX_cvx hY_cl hY_cvx hS_ne hT
          (le_of_lt (hα k).1) (le_of_lt (hα k).2) (z k)
      exact le_trans hstep (mul_le_mul_of_nonneg_left hdwk (le_of_lt hε))
    · -- Case 2: w_k is NOT strictly centralized → Lemma 5 (ii)!
      have hk1 : z k ∈ Metric.ball zbar 1 := Metric.ball_subset_ball (min_le_right _ _) hk_ball
      have hstep := (ecCRM_single_step_rate hX_cl hX_cvx hY_cl hY_cvx heb hT
        (hα k).1 (hα k).2 hk1).2 hstrict
      have hTd : Metric.infDist (T (z k)) (X ∩ Y) ≤ Metric.infDist (z k) (X ∩ Y) :=
        infDist_le_of_admissible hX_cl hX_cvx hY_cl hY_cvx hS_ne hT (z k)
      have hden_ge : 1 - β ≤ 1 - (1 - α k) * β := by nlinarith [(hα k).1]
      have hden_pos : 0 < 1 - (1 - α k) * β := by linarith
      have hrate_le : α k * β / (1 - (1 - α k) * β) ≤ ε := by
        rw [div_le_iff₀ hden_pos]
        have h1 : α k * β < ε * (1 - β) := (lt_div_iff₀ hβ0).mp hk_α
        nlinarith
      have hrate_nn : 0 ≤ α k * β / (1 - (1 - α k) * β) :=
        div_nonneg (mul_nonneg (le_of_lt (hα k).1) (le_of_lt hβ0)) (le_of_lt hden_pos)
      calc Metric.infDist (z (k + 1)) (X ∩ Y)
          ≤ (α k * β / (1 - (1 - α k) * β)) * Metric.infDist (T (z k)) (X ∩ Y) := hstep
        _ ≤ (α k * β / (1 - (1 - α k) * β)) * Metric.infDist (z k) (X ∩ Y) :=
            mul_le_mul_of_nonneg_left hTd hrate_nn
        _ ≤ ε * Metric.infDist (z k) (X ∩ Y) :=
            mul_le_mul_of_nonneg_right hrate_le Metric.infDist_nonneg
  have hdist_quot : Tendsto (fun k => Metric.infDist (z (k + 1)) (X ∩ Y) /
      Metric.infDist (z k) (X ∩ Y)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hev := hsup_dist (ε / 2) (half_pos hε)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    refine ⟨N, fun k hk => ?_⟩
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (div_nonneg Metric.infDist_nonneg Metric.infDist_nonneg)]
    by_cases h0 : Metric.infDist (z k) (X ∩ Y) = 0
    · rw [h0, div_zero]; exact hε
    · have hpos : 0 < Metric.infDist (z k) (X ∩ Y) :=
        lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm h0)
      have hdiv : Metric.infDist (z (k + 1)) (X ∩ Y) / Metric.infDist (z k) (X ∩ Y) ≤ ε / 2 :=
        (div_le_iff₀ hpos).mpr (hN k hk)
      linarith
  have hfejer : IsFejerMonotone (X ∩ Y) z :=
    (ecCRM_global_convergence hX_cl hX_cvx hY_cl hY_cvx hS_ne hT hα z₀).1
  obtain ⟨zbar', _, htend', hsup_iter', hquot_iter'⟩ :=
    hfejer.superlinear_of_superlinear_dist hS_ne (hX_cl.inter hY_cl) (hX_cvx.inter hY_cvx) hsup_dist
  have hzeq : zbar' = zbar := tendsto_nhds_unique htend' htend
  rw [hzeq] at hsup_iter' hquot_iter'
  exact ⟨hsup_dist, hdist_quot, hsup_iter', hquot_iter'⟩

end SmoothGeometry

end ecCRM
