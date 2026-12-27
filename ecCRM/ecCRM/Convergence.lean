import ecCRM.Basic
import Common.Fejer

/-!
# Global and Linear Convergence of ecCRM (`ecCRM.Convergence`)

This module formalizes Theorem 1, Definition 6, Lemmas 4–5, Theorem 2, and Remark 2 of Barros
(*Deep Centralization for the Circumcentered Reflection Method*, `ecCRM/manuscript.tex`):

* **Theorem 1** (`ecCRM_global_convergence`): For arbitrary `(α_k) ⊂ (0, 1)` and admissible `T`,
  the ecCRM iterates `(z_k)` are Fejér monotone with respect to `S = X ∩ Y` and converge to
  some `z̄ ∈ S`.
* **Definition 6** (`HasLocalErrorBound`): local Lipschitz error bound
  `ω * dist(z, X ∩ Y) ≤ maxGap X Y z` on `Metric.ball z̄ r` with `ω ∈ (0, 1)`, `r > 0`, and
  `ebBeta ω = √(1 - ω^2)`.
* **Lemma 4** (`pcrm_linear_advance`): for centralized `z ∈ V`,
  `dist(PCRM(z), S) ≤ β * dist(z, S)`.
* **Lemma 5** (`ecCRM_single_step_rate`): for `z ∈ V` and `α ∈ (0, 1)`:
  (i) `dist(𝒞_α z, S) ≤ β * (α + (1 - α) * β) * dist(T z, S)`;
  (ii) if `N_α z` is not strictly centralized,
       `dist(𝒞_α z, S) ≤ (α * β / (1 - (1 - α) * β)) * dist(T z, S)`.
* **Theorem 2** (`ecCRM_linear_convergence`): with `ᾱ = limsup_k α_k` and
  `ρ = β * (ᾱ + (1 - ᾱ) * β)`:
  1. `(dist(z_k, S))` converges Q-linearly to `0` with constant `≤ ρ`;
  2. `(z_k)` converges R-linearly to `z̄ ∈ S` with constant `≤ ρ`;
  3. `(z_k)` converges Q-linearly to `z̄` with constant `≤ (1 + ω^2 / 4)^(-1/2)`, and
     `β < (1 + ω^2 / 4)^(-1/2)`.
* **Remark 2** (`ecCRM_deep_kernel_rates`): strict improvements over `β_cCRM = (1/2) β^2 (1 + β)`
  via `T = P_Y ∘ P_X` (`β^3 < β_cCRM`), `T_deep = P_Y ∘ P_X ∘ P_Y` with `α_k ≡ 1/2`
  (`β * β_cCRM < β_cCRM`), and `T_deep` with `α_k → 0` (`β^4 < min(β^3, β * β_cCRM)`).
-/

open Set Metric Filter Topology Real BigOperators Finset
open scoped RealInnerProductSpace Classical

namespace ecCRM

open Common

section GlobalAndLinear

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One-step Fejér decrease inequality `eq:iter-ineq` for ecCRM:
`‖z_{k+1} - s‖^2 ≤ ‖z_k - s‖^2 - δ(z_{k+1})^2` for all `s ∈ X ∩ Y`. -/
lemma ecCRM_iter_decrease [CompleteSpace E] {X Y : Set E}
    (hX_cl : IsClosed X) (hX_cvx : Convex ℝ X)
    (hY_cl : IsClosed Y) (hY_cvx : Convex ℝ Y)
    {T : E → E} (hT : IsAdmissible X Y T)
    {α : ℕ → ℝ} (hα : ∀ k, 0 < α k ∧ α k < 1) (z₀ : E)
    {s : E} (hs : s ∈ X ∩ Y) (k : ℕ) :
    ‖ecCRMSeq X Y T α z₀ (k + 1) - s‖ ^ 2 ≤
      ‖ecCRMSeq X Y T α z₀ k - s‖ ^ 2 - (maxGap X Y (ecCRMSeq X Y T α z₀ (k + 1))) ^ 2 := by
  have hX_ne : X.Nonempty := ⟨s, hs.1⟩
  set zk := ecCRMSeq X Y T α z₀ k
  set wk := centralizerOp X T (α k) zk
  have hcent : IsCentralized X Y wk :=
    centralizerOp_isCentralized hX_ne hX_cl hX_cvx hY_cl hY_cvx hT (hα k).1 (hα k).2 zk
  have hdec := pcrmOp_decrease_maxGap hX_cl hX_cvx hY_cl hY_cvx hcent hs
  have hN : ‖wk - s‖ ≤ ‖zk - s‖ :=
    (centralizerOp_norm_sub_le hX_cl hX_cvx hT (le_of_lt (hα k).1) (le_of_lt (hα k).2) hs zk).2
  have hN_sq : ‖wk - s‖ ^ 2 ≤ ‖zk - s‖ ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (wk - s), norm_nonneg (zk - s)]) hN
  have hgap_le : (maxGap X Y (pcrmOp X Y wk)) ^ 2 ≤
      (max (maxGap X Y wk) (maxGap X Y (pcrmOp X Y wk))) ^ 2 := by
    apply sq_le_sq' _ (le_max_right _ _)
    linarith [maxGap_nonneg X Y (pcrmOp X Y wk),
      le_trans (maxGap_nonneg X Y wk) (le_max_left (maxGap X Y wk) (maxGap X Y (pcrmOp X Y wk)))]
  change ‖pcrmOp X Y wk - s‖ ^ 2 ≤ ‖zk - s‖ ^ 2 - (maxGap X Y (pcrmOp X Y wk)) ^ 2
  linarith

/-- **ecCRM Theorem 1** (`thm:ecCRM-conv`, Global convergence of ecCRM):
For arbitrary `(α_k) ⊂ (0, 1)` and any admissible operator `T`, the ecCRM sequence `(z_k)`
in a finite-dimensional real Hilbert space is Fejér monotone with respect to `S = X ∩ Y`
and converges to some `z̄ ∈ S`. -/
theorem ecCRM_global_convergence [FiniteDimensional ℝ E] {X Y : Set E}
    (hX_cl : IsClosed X) (hX_cvx : Convex ℝ X)
    (hY_cl : IsClosed Y) (hY_cvx : Convex ℝ Y)
    (hS_ne : (X ∩ Y).Nonempty)
    {T : E → E} (hT : IsAdmissible X Y T)
    {α : ℕ → ℝ} (hα : ∀ k, 0 < α k ∧ α k < 1) (z₀ : E) :
    IsFejerMonotone (X ∩ Y) (ecCRMSeq X Y T α z₀) ∧
    ∃ zbar ∈ X ∩ Y, Tendsto (ecCRMSeq X Y T α z₀) atTop (𝓝 zbar) := by
  set z := ecCRMSeq X Y T α z₀
  have hfejer : IsFejerMonotone (X ∩ Y) z := by
    intro s hs k
    have hdec := ecCRM_iter_decrease hX_cl hX_cvx hY_cl hY_cvx hT hα z₀ hs k
    have hsq : ‖z (k + 1) - s‖ ^ 2 ≤ ‖z k - s‖ ^ 2 := by
      linarith [sq_nonneg (maxGap X Y (z (k + 1)))]
    nlinarith [norm_nonneg (z (k + 1) - s), norm_nonneg (z k - s)]
  -- Show ∑_{k=0}^{N-1} δ(z_{k+1})^2 ≤ ‖z_0 - s‖^2, hence δ(z_k) → 0
  have ⟨s, hs⟩ := hS_ne
  have hsum_le : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, (maxGap X Y (z (k + 1))) ^ 2 ≤ ‖z 0 - s‖ ^ 2 := by
    intro N
    have htele : ∀ n : ℕ,
        ∑ k ∈ Finset.range n, (maxGap X Y (z (k + 1))) ^ 2 ≤
          ‖z 0 - s‖ ^ 2 - ‖z n - s‖ ^ 2 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ]
        have hstep := ecCRM_iter_decrease hX_cl hX_cvx hY_cl hY_cvx hT hα z₀ hs n
        linarith
    linarith [htele N, sq_nonneg ‖z N - s‖]
  have hsumm : Summable (fun k : ℕ => (maxGap X Y (z (k + 1))) ^ 2) :=
    summable_of_sum_range_le (fun _ => sq_nonneg _) hsum_le
  have hgap_sq_zero : Tendsto (fun k : ℕ => (maxGap X Y (z (k + 1))) ^ 2) atTop (𝓝 0) :=
    hsumm.tendsto_atTop_zero
  have hgap_succ_zero : Tendsto (fun k : ℕ => maxGap X Y (z (k + 1))) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun k : ℕ => Real.sqrt ((maxGap X Y (z (k + 1))) ^ 2)) atTop
        (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.continuousAt.tendsto).comp hgap_sq_zero
    simp only [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun k => ?_
    exact Real.sqrt_sq (maxGap_nonneg X Y (z (k + 1)))
  have hgap_zero : Tendsto (fun k : ℕ => maxGap X Y (z k)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mp hgap_succ_zero
  exact ⟨hfejer, hfejer.tendsto_of_tendsto_maxGap hX_cl hY_cl hS_ne hgap_zero⟩

/-! ### Local Lipschitz Error Bound and Single-Step Linear Rates (Def. 6, Lemmas 4–5) -/

/-- **ecCRM Definition 6 (`def:EB`)**: Local Lipschitz error bound for `(X, Y)` around `zbar ∈ X ∩ Y`
with constant `ω ∈ (0, 1)` on `Metric.ball zbar r` (`r > 0`). -/
structure HasLocalErrorBound (X Y : Set E) (zbar : E) (ω r : ℝ) : Prop where
  zbar_mem : zbar ∈ X ∩ Y
  ω_pos : 0 < ω
  ω_lt_one : ω < 1
  r_pos : 0 < r
  bound : ∀ z ∈ Metric.ball zbar r, ω * Metric.infDist z (X ∩ Y) ≤ maxGap X Y z

/-- Contraction constant `β := √(1 - ω^2)` from eq. (11). -/
noncomputable def ebBeta (ω : ℝ) : ℝ := Real.sqrt (1 - ω ^ 2)

lemma ebBeta_pos {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω < 1) : 0 < ebBeta ω := by
  rw [ebBeta, Real.sqrt_pos]
  nlinarith

lemma ebBeta_lt_one {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω < 1) : ebBeta ω < 1 := by
  rw [ebBeta]
  calc Real.sqrt (1 - ω ^ 2)
      < Real.sqrt 1 := Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
    _ = 1 := Real.sqrt_one

lemma ebBeta_sq {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω < 1) : (ebBeta ω) ^ 2 = 1 - ω ^ 2 :=
  Real.sq_sqrt (by nlinarith)

/-- **ecCRM Lemma 4** (`lem:pcrm-rate`, Linear advance by PCRM):
Under a local error bound on `V = Metric.ball zbar r`, every centralized `z ∈ V` satisfies
`dist(PCRM(z), S) ≤ β * dist(z, S)`. -/
theorem pcrm_linear_advance [CompleteSpace E] {X Y : Set E}
    (hX_cl : IsClosed X) (hX_cvx : Convex ℝ X)
    (hY_cl : IsClosed Y) (hY_cvx : Convex ℝ Y)
    {zbar : E} {ω r : ℝ} (heb : HasLocalErrorBound X Y zbar ω r)
    {z : E} (hzV : z ∈ Metric.ball zbar r) (hcent : IsCentralized X Y z) :
    Metric.infDist (pcrmOp X Y z) (X ∩ Y) ≤ ebBeta ω * Metric.infDist z (X ∩ Y) := by
  have hS_ne : (X ∩ Y).Nonempty := ⟨zbar, heb.zbar_mem⟩
  set s := metricProj (X ∩ Y) z
  have hs : s ∈ X ∩ Y := metricProj_mem hS_ne (hX_cl.inter hY_cl) (hX_cvx.inter hY_cvx) z
  have hdec := pcrmOp_decrease_maxGap hX_cl hX_cvx hY_cl hY_cvx hcent hs
  have hdc : Metric.infDist (pcrmOp X Y z) (X ∩ Y) ≤ ‖pcrmOp X Y z - s‖ := by
    rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hs
  have hdz : ‖z - s‖ = Metric.infDist z (X ∩ Y) :=
    metricProj_norm_eq_infDist hS_ne (hX_cl.inter hY_cl) (hX_cvx.inter hY_cvx) z
  have hgap_ge : ω * Metric.infDist z (X ∩ Y) ≤ maxGap X Y z := heb.bound z hzV
  have hgap_sq : (ω * Metric.infDist z (X ∩ Y)) ^ 2 ≤
      (max (maxGap X Y z) (maxGap X Y (pcrmOp X Y z))) ^ 2 := by
    have hle : ω * Metric.infDist z (X ∩ Y) ≤ max (maxGap X Y z) (maxGap X Y (pcrmOp X Y z)) :=
      le_trans hgap_ge (le_max_left _ _)
    have hlhs_nn : 0 ≤ ω * Metric.infDist z (X ∩ Y) :=
      mul_nonneg (le_of_lt heb.ω_pos) Metric.infDist_nonneg
    have hrhs_nn : 0 ≤ max (maxGap X Y z) (maxGap X Y (pcrmOp X Y z)) :=
      le_trans (maxGap_nonneg X Y z) (le_max_left _ _)
    exact sq_le_sq' (by linarith) hle
  have hdc_sq : (Metric.infDist (pcrmOp X Y z) (X ∩ Y)) ^ 2 ≤ ‖pcrmOp X Y z - s‖ ^ 2 := by
    have hnn1 : 0 ≤ Metric.infDist (pcrmOp X Y z) (X ∩ Y) := Metric.infDist_nonneg
    have hnn2 : 0 ≤ ‖pcrmOp X Y z - s‖ := norm_nonneg _
    exact sq_le_sq' (by linarith) hdc
  have hfinal_sq : (Metric.infDist (pcrmOp X Y z) (X ∩ Y)) ^ 2 ≤
      (ebBeta ω * Metric.infDist z (X ∩ Y)) ^ 2 := by
    rw [mul_pow, ebBeta_sq heb.ω_pos heb.ω_lt_one]
    rw [hdz] at hdec
    nlinarith
  have hrhs_nn : 0 ≤ ebBeta ω * Metric.infDist z (X ∩ Y) :=
    mul_nonneg (le_of_lt (ebBeta_pos heb.ω_pos heb.ω_lt_one)) Metric.infDist_nonneg
  nlinarith [Metric.infDist_nonneg (x := pcrmOp X Y z) (s := X ∩ Y)]

/-- **ecCRM Lemma 5** (`lem:rates`, Single-step rate):
Under a local error bound on `V = Metric.ball zbar r`, for every `z ∈ V` and `α ∈ (0, 1)`:
(i) `dist(𝒞_α z, S) ≤ β * (α + (1 - α) * β) * dist(T z, S)`;
(ii) if `N_α z` is not strictly centralized, then
     `dist(𝒞_α z, S) ≤ (α * β / (1 - (1 - α) * β)) * dist(T z, S)`. -/
theorem ecCRM_single_step_rate [CompleteSpace E] {X Y : Set E}
    (hX_cl : IsClosed X) (hX_cvx : Convex ℝ X)
    (hY_cl : IsClosed Y) (hY_cvx : Convex ℝ Y)
    {zbar : E} {ω r : ℝ} (heb : HasLocalErrorBound X Y zbar ω r)
    {T : E → E} (hT : IsAdmissible X Y T)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {z : E} (hzV : z ∈ Metric.ball zbar r) :
    Metric.infDist (ecCRMOp X Y T α z) (X ∩ Y) ≤
      ebBeta ω * (α + (1 - α) * ebBeta ω) * Metric.infDist (T z) (X ∩ Y) ∧
    (¬ IsStrictlyCentralized X Y (centralizerOp X T α z) →
      Metric.infDist (ecCRMOp X Y T α z) (X ∩ Y) ≤
        (α * ebBeta ω / (1 - (1 - α) * ebBeta ω)) * Metric.infDist (T z) (X ∩ Y)) := by
  have hS_ne : (X ∩ Y).Nonempty := ⟨zbar, heb.zbar_mem⟩
  have hX_ne : X.Nonempty := ⟨zbar, heb.zbar_mem.1⟩
  have hβ0 : 0 < ebBeta ω := ebBeta_pos heb.ω_pos heb.ω_lt_one
  have hβ1 : ebBeta ω < 1 := ebBeta_lt_one heb.ω_pos heb.ω_lt_one
  -- Membership of T z and N_α z in V = ball zbar r:
  have hTzV : T z ∈ Metric.ball zbar r := by
    rw [Metric.mem_ball, dist_eq_norm] at hzV ⊢
    exact lt_of_le_of_lt (hT.2 zbar heb.zbar_mem z) hzV
  have hNzV : centralizerOp X T α z ∈ Metric.ball zbar r := by
    rw [Metric.mem_ball, dist_eq_norm] at hzV ⊢
    exact lt_of_le_of_lt
      (centralizerOp_norm_sub_le hX_cl hX_cvx hT (le_of_lt hα0) (le_of_lt hα1) heb.zbar_mem z).2 hzV
  have hcentN : IsCentralized X Y (centralizerOp X T α z) :=
    centralizerOp_isCentralized hX_ne hX_cl hX_cvx hY_cl hY_cvx hT hα0 hα1 z
  -- Step 1: dist(𝒞_α z, S) ≤ β * dist(N_α z, S)
  have h1 : Metric.infDist (ecCRMOp X Y T α z) (X ∩ Y) ≤
      ebBeta ω * Metric.infDist (centralizerOp X T α z) (X ∩ Y) :=
    pcrm_linear_advance hX_cl hX_cvx hY_cl hY_cvx heb hNzV hcentN
  -- Step 2: convexity of dist(·, S) on N_α z = α • T z + (1 - α) • P_X (T z)
  have hcvx := convexOn_infDist hS_ne (hX_cl.inter hY_cl) (hX_cvx.inter hY_cvx)
  have h2 : Metric.infDist (centralizerOp X T α z) (X ∩ Y) ≤
      α * Metric.infDist (T z) (X ∩ Y) + (1 - α) * Metric.infDist (metricProj X (T z)) (X ∩ Y) := by
    simpa only [centralizerOp, smul_eq_mul] using
      hcvx.2 (Set.mem_univ (T z)) (Set.mem_univ (metricProj X (T z)))
        (le_of_lt hα0) (sub_nonneg.mpr (le_of_lt hα1)) (add_sub_cancel α 1)
  have hraw : Metric.infDist (ecCRMOp X Y T α z) (X ∩ Y) ≤
      ebBeta ω * (α * Metric.infDist (T z) (X ∩ Y) +
        (1 - α) * Metric.infDist (metricProj X (T z)) (X ∩ Y)) :=
    le_trans h1 (mul_le_mul_of_nonneg_left h2 (le_of_lt hβ0))
  -- Part (i): T z ∈ Y is centralized with PCRM(T z) = P_X(T z), so dist(P_X T z, S) ≤ β dist(T z, S)
  have hpart1 : Metric.infDist (ecCRMOp X Y T α z) (X ∩ Y) ≤
      ebBeta ω * (α + (1 - α) * ebBeta ω) * Metric.infDist (T z) (X ∩ Y) := by
    obtain ⟨hcentT, hpcrmT⟩ := pcrmOp_of_mem_right (X := X) hY_cl hY_cvx (hT.1 z)
    have h3 : Metric.infDist (metricProj X (T z)) (X ∩ Y) ≤
        ebBeta ω * Metric.infDist (T z) (X ∩ Y) := by
      rw [← hpcrmT]
      exact pcrm_linear_advance hX_cl hX_cvx hY_cl hY_cvx heb hTzV hcentT
    have hmul : (1 - α) * Metric.infDist (metricProj X (T z)) (X ∩ Y) ≤
        (1 - α) * (ebBeta ω * Metric.infDist (T z) (X ∩ Y)) :=
      mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr (le_of_lt hα1))
    nlinarith
  -- Part (ii): if N_α z is not strictly centralized, N_α z ∈ Y so 𝒞_α z = P_X(N_α z) = P_X(T z)
  refine ⟨hpart1, fun hns => ?_⟩
  have hNzY : centralizerOp X T α z ∈ Y :=
    (centralized_interp hX_ne hX_cl hX_cvx hY_cl hY_cvx (hT.1 z) hα0 hα1).2.1 hns
  have hCeq : ecCRMOp X Y T α z = metricProj X (T z) := by
    rw [ecCRMOp, (pcrmOp_of_mem_right (X := X) hY_cl hY_cvx hNzY).2,
      metricProj_centralizerOp hX_ne hX_cl hX_cvx T (le_of_lt hα0) z]
  rw [← hCeq] at hraw
  have hden_pos : 0 < 1 - (1 - α) * ebBeta ω := by nlinarith
  have hrearr : (1 - (1 - α) * ebBeta ω) * Metric.infDist (ecCRMOp X Y T α z) (X ∩ Y) ≤
      α * ebBeta ω * Metric.infDist (T z) (X ∩ Y) := by linarith
  calc Metric.infDist (ecCRMOp X Y T α z) (X ∩ Y)
      = ((1 - (1 - α) * ebBeta ω) * Metric.infDist (ecCRMOp X Y T α z) (X ∩ Y)) /
          (1 - (1 - α) * ebBeta ω) := by
          rw [mul_div_cancel_left₀ _ (ne_of_gt hden_pos)]
    _ ≤ (α * ebBeta ω * Metric.infDist (T z) (X ∩ Y)) / (1 - (1 - α) * ebBeta ω) :=
        div_le_div_of_nonneg_right hrearr (le_of_lt hden_pos)
    _ = (α * ebBeta ω / (1 - (1 - α) * ebBeta ω)) * Metric.infDist (T z) (X ∩ Y) := by ring

/-- **ecCRM Theorem 2** (`thm:ecCRM-Rlinconv`, Linear convergence of ecCRM):
Let `(α_k) ⊂ (0, 1)` be arbitrary, `z_k → z̄ ∈ S` by Theorem 1, and suppose a local error bound
with constant `ω ∈ (0, 1)` holds around `z̄`. Set `ᾱ := limsup_k α_k`, `β := √(1 - ω^2)`,
and `ρ := β * (ᾱ + (1 - ᾱ) * β)`. Then:
1. `0 ≤ ρ ∧ ρ < 1` and `(dist(z_k, S))` converges Q-linearly to `0` with constant `≤ ρ`;
2. `(z_k)` converges R-linearly to `z̄` with constant `≤ ρ` (both exponential bound and root limsup);
3. `(z_k)` converges Q-linearly to `z̄` with constant `≤ (1 + ω^2 / 4)^(-1/2)` (for all large `k`),
   and `β < (1 + ω^2 / 4)^(-1/2)`. -/
theorem ecCRM_linear_convergence [FiniteDimensional ℝ E] {X Y : Set E}
    (hX_cl : IsClosed X) (hX_cvx : Convex ℝ X)
    (hY_cl : IsClosed Y) (hY_cvx : Convex ℝ Y)
    {T : E → E} (hT : IsAdmissible X Y T)
    {α : ℕ → ℝ} (hα : ∀ k, 0 < α k ∧ α k < 1) (z₀ : E)
    {zbar : E} (htend : Tendsto (ecCRMSeq X Y T α z₀) atTop (𝓝 zbar))
    {ω r : ℝ} (heb : HasLocalErrorBound X Y zbar ω r) :
    let αbar := limsup α atTop
    let β := ebBeta ω
    let ρ := β * (αbar + (1 - αbar) * β)
    0 ≤ ρ ∧ ρ < 1 ∧
    (∀ ε > 0, ∀ᶠ k in atTop,
      Metric.infDist (ecCRMSeq X Y T α z₀ (k + 1)) (X ∩ Y) ≤
        (ρ + ε) * Metric.infDist (ecCRMSeq X Y T α z₀ k) (X ∩ Y)) ∧
    (∀ q > ρ, ∃ C > 0, ∀ k : ℕ, ‖ecCRMSeq X Y T α z₀ k - zbar‖ ≤ C * q ^ k) ∧
    limsup (fun k : ℕ => ‖ecCRMSeq X Y T α z₀ k - zbar‖ ^ ((1 : ℝ) / (k : ℝ))) atTop ≤ ρ ∧
    (∀ᶠ k in atTop,
      ‖ecCRMSeq X Y T α z₀ (k + 1) - zbar‖ ≤
        (1 + ω ^ 2 / 4) ^ (-(1 / 2 : ℝ)) * ‖ecCRMSeq X Y T α z₀ k - zbar‖) ∧
    β < (1 + ω ^ 2 / 4) ^ (-(1 / 2 : ℝ)) := by
  set z := ecCRMSeq X Y T α z₀
  set αbar := limsup α atTop
  set β := ebBeta ω
  set ρ := β * (αbar + (1 - αbar) * β)
  have hS_ne : (X ∩ Y).Nonempty := ⟨zbar, heb.zbar_mem⟩
  have hβ0 : 0 < β := ebBeta_pos heb.ω_pos heb.ω_lt_one
  have hβ1 : β < 1 := ebBeta_lt_one heb.ω_pos heb.ω_lt_one
  -- Bounds 0 ≤ αbar ≤ 1
  have hbdd_α : IsBoundedUnder (· ≤ ·) atTop α :=
    ⟨1, by rw [Filter.eventually_map]; exact Filter.Eventually.of_forall (fun k => le_of_lt (hα k).2)⟩
  have hcobdd_α : IsCoboundedUnder (· ≤ ·) atTop α := by
    refine ⟨0, fun a ha => ?_⟩
    rw [Filter.eventually_map] at ha
    obtain ⟨k, hk⟩ := ha.exists
    exact le_trans (le_of_lt (hα k).1) hk
  have hαbar_nonneg : 0 ≤ αbar :=
    le_limsup_of_le hbdd_α fun b hb => by
      obtain ⟨k, hk⟩ := hb.exists
      exact le_trans (le_of_lt (hα k).1) hk
  have hαbar_le_one : αbar ≤ 1 :=
    limsup_le_of_le hcobdd_α (Filter.Eventually.of_forall fun k => le_of_lt (hα k).2)
  have hρ0 : 0 ≤ ρ := by
    have h1 : 0 ≤ αbar + (1 - αbar) * β := by nlinarith
    exact mul_nonneg (le_of_lt hβ0) h1
  have hρ1 : ρ < 1 := by
    have h1 : αbar + (1 - αbar) * β ≤ 1 := by nlinarith
    calc ρ = β * (αbar + (1 - αbar) * β) := rfl
      _ ≤ β * 1 := mul_le_mul_of_nonneg_left h1 (le_of_lt hβ0)
      _ = β := mul_one β
      _ < 1 := hβ1
  -- Eventual membership z_k ∈ ball zbar r
  have hevV : ∀ᶠ k in atTop, z k ∈ Metric.ball zbar r :=
    htend.eventually (Metric.ball_mem_nhds zbar heb.r_pos)
  -- Claim 1: Q-linear convergence of dist(z_k, S) with constant ≤ ρ
  have hqdist : ∀ ε > 0, ∀ᶠ k in atTop,
      Metric.infDist (z (k + 1)) (X ∩ Y) ≤ (ρ + ε) * Metric.infDist (z k) (X ∩ Y) := by
    intro ε hε
    set δ := ε / (β * (1 - β) + 1)
    have hδ_pos : 0 < δ := div_pos hε (by nlinarith)
    have hev_α : ∀ᶠ k in atTop, α k < αbar + δ :=
      Filter.eventually_lt_of_limsup_lt (by linarith) hbdd_α
    filter_upwards [hevV, hev_α] with k hkV hkα
    have hstep := (ecCRM_single_step_rate hX_cl hX_cvx hY_cl hY_cvx heb hT
      (hα k).1 (hα k).2 hkV).1
    have hTd : Metric.infDist (T (z k)) (X ∩ Y) ≤ Metric.infDist (z k) (X ∩ Y) :=
      infDist_le_of_admissible hX_cl hX_cvx hY_cl hY_cvx hS_ne hT (z k)
    have hcoeff_nn : 0 ≤ β * (α k + (1 - α k) * β) := by
      have h1 : 0 ≤ α k + (1 - α k) * β := by nlinarith [(hα k).1, (hα k).2]
      exact mul_nonneg (le_of_lt hβ0) h1
    have hcoeff_le : β * (α k + (1 - α k) * β) ≤ ρ + ε := by
      have hdiff : β * (α k + (1 - α k) * β) - ρ = β * (1 - β) * (α k - αbar) := by
        simp only [ρ]; ring
      have hprod : β * (1 - β) * (α k - αbar) ≤ β * (1 - β) * δ :=
        mul_le_mul_of_nonneg_left (by linarith) (by nlinarith)
      have hδ_le : β * (1 - β) * δ ≤ ε := by
        simp only [δ]
        have hden : 0 < β * (1 - β) + 1 := by nlinarith
        rw [mul_div_assoc', div_le_iff₀ hden]
        nlinarith
      linarith
    calc Metric.infDist (z (k + 1)) (X ∩ Y)
        ≤ β * (α k + (1 - α k) * β) * Metric.infDist (T (z k)) (X ∩ Y) := hstep
      _ ≤ β * (α k + (1 - α k) * β) * Metric.infDist (z k) (X ∩ Y) :=
          mul_le_mul_of_nonneg_left hTd hcoeff_nn
      _ ≤ (ρ + ε) * Metric.infDist (z k) (X ∩ Y) :=
          mul_le_mul_of_nonneg_right hcoeff_le Metric.infDist_nonneg
  -- Claim 2: R-linear convergence of z_k → zbar via Proposition 1 (iii)
  have hfejer : IsFejerMonotone (X ∩ Y) z :=
    (ecCRM_global_convergence hX_cl hX_cvx hY_cl hY_cvx hS_ne hT hα z₀).1
  obtain ⟨zbar', _, htend', hrlin', hlimsup'⟩ :=
    hfejer.rlinear_of_qlinear_dist hS_ne (hX_cl.inter hY_cl) (hX_cvx.inter hY_cvx) hρ0 hρ1 hqdist
  have hzeq : zbar' = zbar := tendsto_nhds_unique htend' htend
  rw [hzeq] at hrlin' hlimsup'
  -- Claim 3: Q-linear convergence of ‖z_k - zbar‖ with constant (1 + ω^2 / 4)^(-1/2)
  have hQ_iter : ∀ᶠ k in atTop,
      ‖z (k + 1) - zbar‖ ≤ (1 + ω ^ 2 / 4) ^ (-(1 / 2 : ℝ)) * ‖z k - zbar‖ := by
    have hevV_succ : ∀ᶠ k in atTop, z (k + 1) ∈ Metric.ball zbar r :=
      (tendsto_add_atTop_nat 1).eventually hevV
    filter_upwards [hevV_succ] with k hkV1
    have hdec := ecCRM_iter_decrease hX_cl hX_cvx hY_cl hY_cvx hT hα z₀ heb.zbar_mem k
    have hgap1 : ω * Metric.infDist (z (k + 1)) (X ∩ Y) ≤ maxGap X Y (z (k + 1)) :=
      heb.bound (z (k + 1)) hkV1
    have hfejer2 : ‖z (k + 1) - zbar‖ ≤ 2 * Metric.infDist (z (k + 1)) (X ∩ Y) :=
      hfejer.norm_sub_le_two_infDist hS_ne (hX_cl.inter hY_cl) (hX_cvx.inter hY_cvx) htend (k + 1)
    have hgap2 : (ω / 2) * ‖z (k + 1) - zbar‖ ≤ maxGap X Y (z (k + 1)) := by
      have h1 : (ω / 2) * ‖z (k + 1) - zbar‖ ≤ ω * Metric.infDist (z (k + 1)) (X ∩ Y) := by
        nlinarith [heb.ω_pos]
      exact le_trans h1 hgap1
    have hgap_sq : (ω ^ 2 / 4) * ‖z (k + 1) - zbar‖ ^ 2 ≤ (maxGap X Y (z (k + 1))) ^ 2 := by
      have hnn1 : 0 ≤ (ω / 2) * ‖z (k + 1) - zbar‖ :=
        mul_nonneg (div_nonneg (le_of_lt heb.ω_pos) zero_le_two) (norm_nonneg _)
      have hnn2 : 0 ≤ maxGap X Y (z (k + 1)) := maxGap_nonneg X Y (z (k + 1))
      have hsq : ((ω / 2) * ‖z (k + 1) - zbar‖) ^ 2 ≤ (maxGap X Y (z (k + 1))) ^ 2 :=
        sq_le_sq' (by linarith) hgap2
      have heq_sq : ((ω / 2) * ‖z (k + 1) - zbar‖) ^ 2 = (ω ^ 2 / 4) * ‖z (k + 1) - zbar‖ ^ 2 := by
        ring
      linarith
    have hmain_sq : (1 + ω ^ 2 / 4) * ‖z (k + 1) - zbar‖ ^ 2 ≤ ‖z k - zbar‖ ^ 2 := by
      change ‖z (k + 1) - zbar‖ ^ 2 ≤ ‖z k - zbar‖ ^ 2 - (maxGap X Y (z (k + 1))) ^ 2 at hdec
      linarith
    have hbase_pos : 0 < 1 + ω ^ 2 / 4 := by nlinarith [heb.ω_pos]
    have hrpow_sq : ((1 + ω ^ 2 / 4) ^ (-(1 / 2 : ℝ))) ^ 2 = (1 + ω ^ 2 / 4)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hbase_pos)]
      norm_num
      exact Real.rpow_neg_one (1 + ω ^ 2 / 4)
    have hsq_le : ‖z (k + 1) - zbar‖ ^ 2 ≤
        ((1 + ω ^ 2 / 4) ^ (-(1 / 2 : ℝ)) * ‖z k - zbar‖) ^ 2 := by
      rw [mul_pow, hrpow_sq]
      have hdiv : ‖z (k + 1) - zbar‖ ^ 2 ≤ (1 + ω ^ 2 / 4)⁻¹ * ‖z k - zbar‖ ^ 2 := by
        rw [inv_mul_eq_div, le_div_iff₀ hbase_pos]
        linarith
      exact hdiv
    have hrhs_nn : 0 ≤ (1 + ω ^ 2 / 4) ^ (-(1 / 2 : ℝ)) * ‖z k - zbar‖ :=
      mul_nonneg (Real.rpow_nonneg (le_of_lt hbase_pos) _) (norm_nonneg _)
    nlinarith [norm_nonneg (z (k + 1) - zbar)]
  -- Claim 4: β < (1 + ω^2 / 4)^(-1/2)
  have hβ_lt_Q : β < (1 + ω ^ 2 / 4) ^ (-(1 / 2 : ℝ)) := by
    have hbase_pos : 0 < 1 + ω ^ 2 / 4 := by nlinarith [heb.ω_pos]
    have hω_sq_pos : 0 < ω ^ 2 := sq_pos_of_pos heb.ω_pos
    have hprod_lt1 : (1 - ω ^ 2) * (1 + ω ^ 2 / 4) < 1 := by nlinarith
    have hlt_inv : 1 - ω ^ 2 < (1 + ω ^ 2 / 4)⁻¹ := by
      rw [← one_div, lt_div_iff₀ hbase_pos]
      exact hprod_lt1
    have hrpow_eq : (1 + ω ^ 2 / 4) ^ (-(1 / 2 : ℝ)) = Real.sqrt (1 + ω ^ 2 / 4)⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_mul (le_of_lt hbase_pos)]
      norm_num
    rw [hrpow_eq]
    exact Real.sqrt_lt_sqrt (by nlinarith [heb.ω_pos, heb.ω_lt_one]) hlt_inv
  exact ⟨hρ0, hρ1, hqdist, hrlin', hlimsup', hQ_iter, hβ_lt_Q⟩

/-! ### Remark 2: Strict Rate Improvements via Modular Kernels and Vanishing Steps -/

/-- **ecCRM Remark 2** (`rem:deep-kernel`):
Benchmarking against `β_cCRM = (1 / 2) * β^2 * (1 + β)` (with `β = √(1 - ω^2) ∈ (0, 1)`):
1. `T = P_Y ∘ P_X` satisfies `dist(T z, S) ≤ β * dist(z, S)` on `V`, so with `α_k → 0` the
   asymptotic distance rate is bounded by `β^3 < β_cCRM`.
2. `T_deep = P_Y ∘ P_X ∘ P_Y` satisfies `dist(T_deep z, S) ≤ β^2 * dist(z, S)` on `V`, so with
   fixed `α_k ≡ 1 / 2` the asymptotic distance rate is bounded by `β * β_cCRM < β_cCRM`.
3. `T_deep` combined with `α_k → 0` achieves asymptotic distance rate bounded by
   `β^4 < min (β^3) (β * β_cCRM)`. -/
theorem ecCRM_deep_kernel_rates [CompleteSpace E] {X Y : Set E}
    (hX_cl : IsClosed X) (hX_cvx : Convex ℝ X)
    (hY_cl : IsClosed Y) (hY_cvx : Convex ℝ Y)
    {zbar : E} {ω r : ℝ} (heb : HasLocalErrorBound X Y zbar ω r) :
    let β := ebBeta ω
    let β_cCRM := (1 / 2 : ℝ) * β ^ 2 * (1 + β)
    -- Strict rate hierarchy:
    (β ^ 3 < β_cCRM ∧ β * β_cCRM < β_cCRM ∧ β ^ 4 < min (β ^ 3) (β * β_cCRM)) ∧
    -- Kernel contractions on V:
    (∀ z ∈ Metric.ball zbar r,
      Metric.infDist ((metricProj Y ∘ metricProj X) z) (X ∩ Y) ≤ β * Metric.infDist z (X ∩ Y)) ∧
    (∀ z ∈ Metric.ball zbar r,
      Metric.infDist ((metricProj Y ∘ metricProj X ∘ metricProj Y) z) (X ∩ Y) ≤
        β ^ 2 * Metric.infDist z (X ∩ Y)) ∧
    -- Single-step ecCRM rate bounds on V:
    (∀ (α : ℝ), 0 < α → α < 1 → ∀ z ∈ Metric.ball zbar r,
      Metric.infDist (ecCRMOp X Y (metricProj Y ∘ metricProj X) α z) (X ∩ Y) ≤
        β ^ 2 * (α + (1 - α) * β) * Metric.infDist z (X ∩ Y)) ∧
    (∀ z ∈ Metric.ball zbar r,
      Metric.infDist (ecCRMOp X Y (metricProj Y ∘ metricProj X ∘ metricProj Y) (1 / 2) z) (X ∩ Y) ≤
        (β * β_cCRM) * Metric.infDist z (X ∩ Y)) ∧
    (∀ (α : ℝ), 0 < α → α < 1 → ∀ z ∈ Metric.ball zbar r,
      Metric.infDist (ecCRMOp X Y (metricProj Y ∘ metricProj X ∘ metricProj Y) α z) (X ∩ Y) ≤
        β ^ 3 * (α + (1 - α) * β) * Metric.infDist z (X ∩ Y)) := by
  set β := ebBeta ω
  set β_cCRM := (1 / 2 : ℝ) * β ^ 2 * (1 + β)
  have hX_ne : X.Nonempty := ⟨zbar, heb.zbar_mem.1⟩
  have hY_ne : Y.Nonempty := ⟨zbar, heb.zbar_mem.2⟩
  have hS_ne : (X ∩ Y).Nonempty := ⟨zbar, heb.zbar_mem⟩
  have hβ0 : 0 < β := ebBeta_pos heb.ω_pos heb.ω_lt_one
  have hβ1 : β < 1 := ebBeta_lt_one heb.ω_pos heb.ω_lt_one
  -- 1. Strict algebraic inequalities
  have hstrict : β ^ 3 < β_cCRM ∧ β * β_cCRM < β_cCRM ∧ β ^ 4 < min (β ^ 3) (β * β_cCRM) := by
    have h1 : β ^ 3 < β_cCRM := by simp only [β_cCRM]; nlinarith [sq_pos_of_pos hβ0]
    have hβc_pos : 0 < β_cCRM := by simp only [β_cCRM]; positivity
    have h2 : β * β_cCRM < β_cCRM := by nlinarith
    have h3a : β ^ 4 < β ^ 3 := by nlinarith [pow_pos hβ0 3]
    have h3b : β ^ 4 < β * β_cCRM := by
      have : β ^ 4 = β * β ^ 3 := by ring
      rw [this]; exact mul_lt_mul_of_pos_left h1 hβ0
    exact ⟨h1, h2, lt_min h3a h3b⟩
  -- Helper: dist(P_X z, S) ≤ dist(z, S) and dist(P_Y z, S) ≤ dist(z, S)
  have hd_PX_le : ∀ z : E, Metric.infDist (metricProj X z) (X ∩ Y) ≤ Metric.infDist z (X ∩ Y) := by
    intro z
    set p := metricProj (X ∩ Y) z
    have hp : p ∈ X ∩ Y := metricProj_mem hS_ne (hX_cl.inter hY_cl) (hX_cvx.inter hY_cvx) z
    calc Metric.infDist (metricProj X z) (X ∩ Y)
        ≤ ‖metricProj X z - p‖ := by rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hp
      _ ≤ ‖z - p‖ := metricProj_norm_sub_le hX_ne hX_cl hX_cvx z hp.1
      _ = Metric.infDist z (X ∩ Y) :=
          metricProj_norm_eq_infDist hS_ne (hX_cl.inter hY_cl) (hX_cvx.inter hY_cvx) z
  have hd_PY_le : ∀ z : E, Metric.infDist (metricProj Y z) (X ∩ Y) ≤ Metric.infDist z (X ∩ Y) :=
    infDist_le_of_admissible hX_cl hX_cvx hY_cl hY_cvx hS_ne
      (isAdmissible_projY hY_ne hY_cl hY_cvx)
  -- 2. Kernel T = P_Y ∘ P_X contraction on V
  have hT1 : ∀ z ∈ Metric.ball zbar r,
      Metric.infDist ((metricProj Y ∘ metricProj X) z) (X ∩ Y) ≤ β * Metric.infDist z (X ∩ Y) := by
    intro z hzV
    have hPX_V : metricProj X z ∈ Metric.ball zbar r := by
      rw [Metric.mem_ball, dist_eq_norm] at hzV ⊢
      exact lt_of_le_of_lt (metricProj_norm_sub_le hX_ne hX_cl hX_cvx z heb.zbar_mem.1) hzV
    obtain ⟨hcent, hpcrm⟩ := pcrmOp_of_mem_left (Y := Y) hX_cl hX_cvx
      (metricProj_mem hX_ne hX_cl hX_cvx z)
    calc Metric.infDist (metricProj Y (metricProj X z)) (X ∩ Y)
        = Metric.infDist (pcrmOp X Y (metricProj X z)) (X ∩ Y) := by rw [hpcrm]
      _ ≤ β * Metric.infDist (metricProj X z) (X ∩ Y) :=
          pcrm_linear_advance hX_cl hX_cvx hY_cl hY_cvx heb hPX_V hcent
      _ ≤ β * Metric.infDist z (X ∩ Y) :=
          mul_le_mul_of_nonneg_left (hd_PX_le z) (le_of_lt hβ0)
  -- 3. Deep kernel T_deep = P_Y ∘ P_X ∘ P_Y contraction on V
  have hT2 : ∀ z ∈ Metric.ball zbar r,
      Metric.infDist ((metricProj Y ∘ metricProj X ∘ metricProj Y) z) (X ∩ Y) ≤
        β ^ 2 * Metric.infDist z (X ∩ Y) := by
    intro z hzV
    have hPY_V : metricProj Y z ∈ Metric.ball zbar r := by
      rw [Metric.mem_ball, dist_eq_norm] at hzV ⊢
      exact lt_of_le_of_lt (metricProj_norm_sub_le hY_ne hY_cl hY_cvx z heb.zbar_mem.2) hzV
    have hPXY_V : metricProj X (metricProj Y z) ∈ Metric.ball zbar r := by
      rw [Metric.mem_ball, dist_eq_norm] at hPY_V ⊢
      exact lt_of_le_of_lt (metricProj_norm_sub_le hX_ne hX_cl hX_cvx _ heb.zbar_mem.1) hPY_V
    obtain ⟨hcent1, hpcrm1⟩ := pcrmOp_of_mem_right (X := X) hY_cl hY_cvx
      (metricProj_mem hY_ne hY_cl hY_cvx z)
    obtain ⟨hcent2, hpcrm2⟩ := pcrmOp_of_mem_left (Y := Y) hX_cl hX_cvx
      (metricProj_mem hX_ne hX_cl hX_cvx (metricProj Y z))
    calc Metric.infDist (metricProj Y (metricProj X (metricProj Y z))) (X ∩ Y)
        = Metric.infDist (pcrmOp X Y (metricProj X (metricProj Y z))) (X ∩ Y) := by rw [hpcrm2]
      _ ≤ β * Metric.infDist (metricProj X (metricProj Y z)) (X ∩ Y) :=
          pcrm_linear_advance hX_cl hX_cvx hY_cl hY_cvx heb hPXY_V hcent2
      _ = β * Metric.infDist (pcrmOp X Y (metricProj Y z)) (X ∩ Y) := by rw [hpcrm1]
      _ ≤ β * (β * Metric.infDist (metricProj Y z) (X ∩ Y)) :=
          mul_le_mul_of_nonneg_left
            (pcrm_linear_advance hX_cl hX_cvx hY_cl hY_cvx heb hPY_V hcent1) (le_of_lt hβ0)
      _ ≤ β * (β * Metric.infDist z (X ∩ Y)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hd_PY_le z) (le_of_lt hβ0))
            (le_of_lt hβ0)
      _ = β ^ 2 * Metric.infDist z (X ∩ Y) := by ring
  -- 4. Combined single-step ecCRM bounds
  have hAdm1 := (isAdmissible_projY_projX hX_ne hX_cl hX_cvx hY_ne hY_cl hY_cvx).1
  have hAdm2 := (isAdmissible_deepKernel hX_ne hX_cl hX_cvx hY_ne hY_cl hY_cvx).1
  refine ⟨hstrict, hT1, hT2, ?_, ?_, ?_⟩
  · intro α hα0 hα1 z hzV
    have hstep := (ecCRM_single_step_rate hX_cl hX_cvx hY_cl hY_cvx heb hAdm1 hα0 hα1 hzV).1
    have hcoeff_nn : 0 ≤ β * (α + (1 - α) * β) := by
      have : 0 ≤ α + (1 - α) * β := by nlinarith
      exact mul_nonneg (le_of_lt hβ0) this
    calc Metric.infDist (ecCRMOp X Y (metricProj Y ∘ metricProj X) α z) (X ∩ Y)
        ≤ β * (α + (1 - α) * β) * Metric.infDist ((metricProj Y ∘ metricProj X) z) (X ∩ Y) := hstep
      _ ≤ β * (α + (1 - α) * β) * (β * Metric.infDist z (X ∩ Y)) :=
          mul_le_mul_of_nonneg_left (hT1 z hzV) hcoeff_nn
      _ = β ^ 2 * (α + (1 - α) * β) * Metric.infDist z (X ∩ Y) := by ring
  · intro z hzV
    have hstep := (ecCRM_single_step_rate hX_cl hX_cvx hY_cl hY_cvx heb hAdm2
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hzV).1
    have hcoeff_nn : 0 ≤ β * (1 / 2 + (1 - 1 / 2) * β) := by positivity
    calc Metric.infDist (ecCRMOp X Y (metricProj Y ∘ metricProj X ∘ metricProj Y) (1 / 2) z) (X ∩ Y)
        ≤ β * (1 / 2 + (1 - 1 / 2) * β) *
            Metric.infDist ((metricProj Y ∘ metricProj X ∘ metricProj Y) z) (X ∩ Y) := hstep
      _ ≤ β * (1 / 2 + (1 - 1 / 2) * β) * (β ^ 2 * Metric.infDist z (X ∩ Y)) :=
          mul_le_mul_of_nonneg_left (hT2 z hzV) hcoeff_nn
      _ = (β * β_cCRM) * Metric.infDist z (X ∩ Y) := by simp only [β_cCRM]; ring
  · intro α hα0 hα1 z hzV
    have hstep := (ecCRM_single_step_rate hX_cl hX_cvx hY_cl hY_cvx heb hAdm2 hα0 hα1 hzV).1
    have hcoeff_nn : 0 ≤ β * (α + (1 - α) * β) := by
      have : 0 ≤ α + (1 - α) * β := by nlinarith
      exact mul_nonneg (le_of_lt hβ0) this
    calc Metric.infDist (ecCRMOp X Y (metricProj Y ∘ metricProj X ∘ metricProj Y) α z) (X ∩ Y)
        ≤ β * (α + (1 - α) * β) *
            Metric.infDist ((metricProj Y ∘ metricProj X ∘ metricProj Y) z) (X ∩ Y) := hstep
      _ ≤ β * (α + (1 - α) * β) * (β ^ 2 * Metric.infDist z (X ∩ Y)) :=
          mul_le_mul_of_nonneg_left (hT2 z hzV) hcoeff_nn
      _ = β ^ 3 * (α + (1 - α) * β) * Metric.infDist z (X ∩ Y) := by ring

end GlobalAndLinear

end ecCRM
