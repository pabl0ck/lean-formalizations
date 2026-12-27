import Halpern.Preliminaries
import Halpern.Sequences

/-!
# Main Convergence and Rate Theorems (Section 3 of Barros et al.)

This module formalizes all main theoretical results of Section 3, stated both for
time-varying operator sequences `x_{k+1} = α_k x₀ + (1 - α_k) T_k x_k` (as noted in the
Introduction and end of Section 3.2) and specialized to a single operator `T`:

* **Theorem 3.2** (`halpernSeq_tendsto_metricProj`, `halpernIter_tendsto_metricProj`):
  Global strong convergence `x_k → P_S(x₀)` under Assumption 2.3 and standard stepsize
  conditions `α_k ∈ [0, 1]`, `α_k → 0`, `∑ α_k = ∞`.
* **Theorem 3.3** (`halpernSeq_dist_rate`, `halpernSeq_dist_isBigO`, `halpernIter_dist_rate`):
  Explicit asymptotic rate `𝔇(x_k) = O(α_k^{γ/(2-γ)})` under a `γ`-Hölder error bound.
* **Theorem 3.4** (`halpernSeq_norm_rate`, `halpernSeq_norm_isBigO`, `halpernIter_norm_rate`):
  Explicit asymptotic norm-error rate `‖x_k - P_S(x₀)‖ = O(α_k^{γ/(4-2γ)})`.
* **Corollary 3.5** (`halpernSeq_norm_rate_linear`, `halpernSeq_norm_isBigO_linear`):
  Linear regularity / Slater regime (`γ = 1`), giving `O(α_k^{1/2})`.
* **Corollary 3.6** (`harmonicStepsize_stepsizeSeq`, `halpernSeq_harmonic_isBigO`,
  `halpernSeq_harmonic_complexity`):
  Harmonic stepsizes `α_k = 1 / (k + 1)` and iteration complexity `O(ε^{-(4 γ⁻¹ - 2)})`.
* **Remark 3.7** (`harmonicAsympFactor_min`):
  Within the harmonic family `α_k = 1 / (μ (k + 1))`, `μ_* = 2 - γ` minimizes the
  asymptotic constant in Theorem 3.4.
-/

open Set Filter Metric Topology BigOperators Finset Real
open scoped RealInnerProductSpace

namespace Halpern

section HalpernDefinition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Time-varying Halpern iteration `x_{k+1} = α_k x₀ + (1 - α_k) T_k x_k` with `x_0 = x₀`. -/
def halpernSeq (T : ℕ → E → E) (α : ℕ → ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 => α k • x₀ + (1 - α k) • T k (halpernSeq T α x₀ k)

/-- Single-operator Halpern iteration `x_{k+1} = α_k x₀ + (1 - α_k) T x_k` with `x_0 = x₀`. -/
def halpernIter (T : E → E) (α : ℕ → ℝ) (x₀ : E) : ℕ → E :=
  halpernSeq (fun _ => T) α x₀

@[simp]
lemma halpernSeq_zero (T : ℕ → E → E) (α : ℕ → ℝ) (x₀ : E) :
    halpernSeq T α x₀ 0 = x₀ := rfl

@[simp]
lemma halpernSeq_succ (T : ℕ → E → E) (α : ℕ → ℝ) (x₀ : E) (k : ℕ) :
    halpernSeq T α x₀ (k + 1) = α k • x₀ + (1 - α k) • T k (halpernSeq T α x₀ k) := rfl

@[simp]
lemma halpernIter_zero (T : E → E) (α : ℕ → ℝ) (x₀ : E) :
    halpernIter T α x₀ 0 = x₀ := rfl

@[simp]
lemma halpernIter_succ (T : E → E) (α : ℕ → ℝ) (x₀ : E) (k : ℕ) :
    halpernIter T α x₀ (k + 1) = α k • x₀ + (1 - α k) • T (halpernIter T α x₀ k) := rfl

/-- Exact squared-norm convexity identity in a real inner product space:
`‖a • u + (1 - a) • v‖^2 = a ‖u‖^2 + (1 - a) ‖v‖^2 - a (1 - a) ‖u - v‖^2`. -/
lemma norm_sq_convex_comb_le {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (u v : E) :
    ‖a • u + (1 - a) • v‖ ^ 2 ≤ a * ‖u‖ ^ 2 + (1 - a) * ‖v‖ ^ 2 := by
  have hexp : ‖a • u + (1 - a) • v‖ ^ 2 =
      a ^ 2 * ‖u‖ ^ 2 + 2 * a * (1 - a) * ⟪u, v⟫ + (1 - a) ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha0,
      Real.norm_of_nonneg (sub_nonneg.mpr ha1), inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    ring
  have hdiff : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, v⟫ + ‖v‖ ^ 2 := norm_sub_sq_real u v
  have hid : a * ‖u‖ ^ 2 + (1 - a) * ‖v‖ ^ 2 - ‖a • u + (1 - a) • v‖ ^ 2 =
      a * (1 - a) * ‖u - v‖ ^ 2 := by
    rw [hexp, hdiff]; ring
  have hnn : 0 ≤ a * (1 - a) * ‖u - v‖ ^ 2 :=
    mul_nonneg (mul_nonneg ha0 (sub_nonneg.mpr ha1)) (sq_nonneg _)
  linarith

/-- One-step squared-norm estimate (eq. (3.5)) for the Halpern iteration. -/
lemma halpernSeq_norm_sq_step {m : ℕ} {U : Fin m → Set E}
    {T : ℕ → E → E} {α : ℕ → ℝ} {x₀ : E} {c₀ : ℝ}
    (hα : ∀ k, 0 ≤ α k ∧ α k ≤ 1)
    (hdec : ∀ k, ∀ s ∈ interSet U,
      ‖T k (halpernSeq T α x₀ k) - s‖ ^ 2 ≤
        ‖halpernSeq T α x₀ k - s‖ ^ 2 - c₀ * (maxViolation U (halpernSeq T α x₀ k)) ^ 2)
    {s : E} (hs : s ∈ interSet U) (k : ℕ) :
    ‖halpernSeq T α x₀ (k + 1) - s‖ ^ 2 ≤
      (1 - α k) * ‖halpernSeq T α x₀ k - s‖ ^ 2 + α k * ‖x₀ - s‖ ^ 2 -
        c₀ * (1 - α k) * (maxViolation U (halpernSeq T α x₀ k)) ^ 2 := by
  set x := halpernSeq T α x₀
  have hsub : x (k + 1) - s = α k • (x₀ - s) + (1 - α k) • (T k (x k) - s) := by
    simp only [x, halpernSeq_succ, smul_sub]
    calc α k • x₀ + (1 - α k) • T k (x k) - s
        = α k • x₀ + (1 - α k) • T k (x k) - (α k + (1 - α k)) • s := by simp
      _ = (α k • x₀ - α k • s) + ((1 - α k) • T k (x k) - (1 - α k) • s) := by
          rw [add_smul]; abel
  have hcvx := norm_sq_convex_comb_le (hα k).1 (hα k).2 (x₀ - s) (T k (x k) - s)
  rw [← hsub] at hcvx
  have hT := hdec k s hs
  have h1m : 0 ≤ 1 - α k := sub_nonneg.mpr (hα k).2
  have hmul := mul_le_mul_of_nonneg_left hT h1m
  linarith

/-- Uniform norm bound `‖x_k - s‖ ≤ ‖x₀ - s‖` for all `s ∈ S` and all `k`. -/
lemma halpernSeq_norm_sub_le {m : ℕ} {U : Fin m → Set E}
    {T : ℕ → E → E} {α : ℕ → ℝ} {x₀ : E} {c₀ : ℝ}
    (hc₀ : 0 ≤ c₀) (hα : ∀ k, 0 ≤ α k ∧ α k ≤ 1)
    (hdec : ∀ k, ∀ s ∈ interSet U,
      ‖T k (halpernSeq T α x₀ k) - s‖ ^ 2 ≤
        ‖halpernSeq T α x₀ k - s‖ ^ 2 - c₀ * (maxViolation U (halpernSeq T α x₀ k)) ^ 2)
    {s : E} (hs : s ∈ interSet U) (k : ℕ) :
    ‖halpernSeq T α x₀ k - s‖ ≤ ‖x₀ - s‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := halpernSeq_norm_sq_step hα hdec hs k
    have h1m : 0 ≤ 1 - α k := sub_nonneg.mpr (hα k).2
    have hdrop : 0 ≤ c₀ * (1 - α k) * (maxViolation U (halpernSeq T α x₀ k)) ^ 2 :=
      mul_nonneg (mul_nonneg hc₀ h1m) (sq_nonneg _)
    have hih_sq : ‖halpernSeq T α x₀ k - s‖ ^ 2 ≤ ‖x₀ - s‖ ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (halpernSeq T α x₀ k - s), norm_nonneg (x₀ - s)]) ih
    have hsq : ‖halpernSeq T α x₀ (k + 1) - s‖ ^ 2 ≤ ‖x₀ - s‖ ^ 2 := by
      have h1 : (1 - α k) * ‖halpernSeq T α x₀ k - s‖ ^ 2 ≤ (1 - α k) * ‖x₀ - s‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hih_sq h1m
      linarith
    nlinarith [norm_nonneg (halpernSeq T α x₀ (k + 1) - s), norm_nonneg (x₀ - s)]

/-- If the anchor `x₀` already lies in `S`, all Halpern iterates equal `x₀`. -/
lemma halpernSeq_eq_of_mem {m : ℕ} {U : Fin m → Set E}
    {T : ℕ → E → E} {α : ℕ → ℝ} {x₀ : E} {c₀ : ℝ}
    (hc₀ : 0 ≤ c₀) (hα : ∀ k, 0 ≤ α k ∧ α k ≤ 1)
    (hdec : ∀ k, ∀ s ∈ interSet U,
      ‖T k (halpernSeq T α x₀ k) - s‖ ^ 2 ≤
        ‖halpernSeq T α x₀ k - s‖ ^ 2 - c₀ * (maxViolation U (halpernSeq T α x₀ k)) ^ 2)
    (hx₀ : x₀ ∈ interSet U) (k : ℕ) :
    halpernSeq T α x₀ k = x₀ := by
  have h := halpernSeq_norm_sub_le hc₀ hα hdec hx₀ k
  simp only [sub_self, norm_zero] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))

/-- The Halpern sequence stays in a closed ball around any `s ∈ S`, hence is bounded. -/
lemma halpernSeq_isBounded {m : ℕ} {U : Fin m → Set E}
    {T : ℕ → E → E} {α : ℕ → ℝ} {x₀ : E} {c₀ : ℝ}
    (hS_ne : (interSet U).Nonempty)
    (hc₀ : 0 ≤ c₀) (hα : ∀ k, 0 ≤ α k ∧ α k ≤ 1)
    (hdec : ∀ k, ∀ s ∈ interSet U,
      ‖T k (halpernSeq T α x₀ k) - s‖ ^ 2 ≤
        ‖halpernSeq T α x₀ k - s‖ ^ 2 - c₀ * (maxViolation U (halpernSeq T α x₀ k)) ^ 2) :
    Bornology.IsBounded (Set.range (halpernSeq T α x₀)) := by
  obtain ⟨s, hs⟩ := hS_ne
  refine (Metric.isBounded_closedBall (x := s) (r := ‖x₀ - s‖)).subset ?_
  rintro _ ⟨k, rfl⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact halpernSeq_norm_sub_le hc₀ hα hdec hs k

/-- Key inner-product recursion (used in both Theorem 3.2 and Theorem 3.4):
`‖x_{k+1} - s‖^2 ≤ (1 - α_k)^2 ‖x_k - s‖^2 + 2 α_k ⟪x_{k+1} - s, x₀ - s⟫`. -/
lemma halpernSeq_norm_sq_inner_step {m : ℕ} {U : Fin m → Set E}
    {T : ℕ → E → E} {α : ℕ → ℝ} {x₀ : E} {c₀ : ℝ}
    (hc₀ : 0 ≤ c₀)
    (hdec : ∀ k, ∀ s ∈ interSet U,
      ‖T k (halpernSeq T α x₀ k) - s‖ ^ 2 ≤
        ‖halpernSeq T α x₀ k - s‖ ^ 2 - c₀ * (maxViolation U (halpernSeq T α x₀ k)) ^ 2)
    {s : E} (hs : s ∈ interSet U) (k : ℕ) :
    ‖halpernSeq T α x₀ (k + 1) - s‖ ^ 2 ≤
      (1 - α k) ^ 2 * ‖halpernSeq T α x₀ k - s‖ ^ 2 +
        2 * α k * ⟪halpernSeq T α x₀ (k + 1) - s, x₀ - s⟫ := by
  set x := halpernSeq T α x₀
  have hsub : (x (k + 1) - s) - α k • (x₀ - s) = (1 - α k) • (T k (x k) - s) := by
    simp only [x, halpernSeq_succ, smul_sub, sub_smul, one_smul]
    abel
  have hlhs : ‖(x (k + 1) - s) - α k • (x₀ - s)‖ ^ 2 =
      ‖x (k + 1) - s‖ ^ 2 - 2 * α k * ⟪x (k + 1) - s, x₀ - s⟫ +
        (α k) ^ 2 * ‖x₀ - s‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hrhs : ‖(1 - α k) • (T k (x k) - s)‖ ^ 2 =
      (1 - α k) ^ 2 * ‖T k (x k) - s‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hT_le : ‖T k (x k) - s‖ ^ 2 ≤ ‖x k - s‖ ^ 2 := by
    have h1 := hdec k s hs
    have h2 : 0 ≤ c₀ * (maxViolation U (x k)) ^ 2 := mul_nonneg hc₀ (sq_nonneg _)
    linarith
  have hle : ‖(x (k + 1) - s) - α k • (x₀ - s)‖ ^ 2 ≤ (1 - α k) ^ 2 * ‖x k - s‖ ^ 2 := by
    rw [hsub, hrhs]
    exact mul_le_mul_of_nonneg_left hT_le (sq_nonneg _)
  rw [hlhs] at hle
  have hnn : 0 ≤ (α k) ^ 2 * ‖x₀ - s‖ ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  linarith

end HalpernDefinition

/-! ### Section 3.1: Theorem 3.2 (Global strong convergence) -/

section GlobalConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {m : ℕ}

/-- **Theorem 3.2** (`thm:globalconv`, time-varying operator version):
Let `U₁, …, Uₘ` be closed convex sets in a finite-dimensional real inner product space with
nonempty intersection `S`. Suppose `(T_k)` satisfies the uniform local decrease inequality
along the Halpern iterates `(x_k)`, and `(α_k) ⊂ [0, 1]` satisfies `α_k → 0` and
`∑ α_k = ∞`. Then `x_k → P_S(x₀)`. -/
theorem halpernSeq_tendsto_metricProj {U : Fin m → Set E}
    (hU_cl : ∀ i, IsClosed (U i)) (hU_cvx : ∀ i, Convex ℝ (U i))
    (hS_ne : (interSet U).Nonempty)
    {T : ℕ → E → E} {α : ℕ → ℝ} {x₀ : E} {c₀ : ℝ}
    (hc₀ : 0 < c₀)
    (hdec : ∀ k, ∀ s ∈ interSet U,
      ‖T k (halpernSeq T α x₀ k) - s‖ ^ 2 ≤
        ‖halpernSeq T α x₀ k - s‖ ^ 2 - c₀ * (maxViolation U (halpernSeq T α x₀ k)) ^ 2)
    (hα_mem : ∀ k, 0 ≤ α k ∧ α k ≤ 1)
    (hα_zero : Tendsto α atTop (𝓝 0))
    (hα_sum : Tendsto (fun N => ∑ k ∈ Finset.range N, α k) atTop atTop) :
    Tendsto (halpernSeq T α x₀) atTop (𝓝 (metricProj (interSet U) x₀)) := by
  set S := interSet U
  have hS_cl : IsClosed S := interSet_isClosed hU_cl
  have hS_cvx : Convex ℝ S := interSet_convex hU_cvx
  set x := halpernSeq T α x₀
  set sstar := metricProj S x₀
  have hsstar : sstar ∈ S := metricProj_mem hS_ne hS_cl hS_cvx x₀
  have hbdd : Bornology.IsBounded (Set.range x) :=
    halpernSeq_isBounded hS_ne (le_of_lt hc₀) hα_mem hdec
  -- Step 1: Show d(x_k) → 0 using Lemma 3.1 and Lemma 2.1.
  set b : ℝ := (2 * ‖x₀ - sstar‖) ^ 2
  have hb_nonneg : 0 ≤ b := sq_nonneg _
  have hd_rec : ∀ k,
      (distToInter U (x (k + 1))) ^ 2 ≤
        (distToInter U (x k)) ^ 2 + α k * b -
          c₀ * (1 - α k) * (maxViolation U (x k)) ^ 2 := by
    intro k
    set pk := metricProj S (x k)
    have hpk : pk ∈ S := metricProj_mem hS_ne hS_cl hS_cvx (x k)
    have hd_xk : ‖x k - pk‖ = distToInter U (x k) :=
      metricProj_norm_eq_infDist hS_ne hS_cl hS_cvx (x k)
    have hd_succ : distToInter U (x (k + 1)) ≤ ‖x (k + 1) - pk‖ := by
      rw [← dist_eq_norm]
      exact Metric.infDist_le_dist_of_mem hpk
    have hd_succ_sq : (distToInter U (x (k + 1))) ^ 2 ≤ ‖x (k + 1) - pk‖ ^ 2 :=
      sq_le_sq' (by linarith [distToInter_nonneg U (x (k + 1)), norm_nonneg (x (k + 1) - pk)]) hd_succ
    have hstep : ‖x (k + 1) - pk‖ ^ 2 ≤
        (1 - α k) * ‖x k - pk‖ ^ 2 + α k * ‖x₀ - pk‖ ^ 2 -
          c₀ * (1 - α k) * (maxViolation U (x k)) ^ 2 :=
      halpernSeq_norm_sq_step hα_mem hdec hpk k
    -- Bound ‖x₀ - pk‖^2 ≤ b
    have hpk_bound : ‖x₀ - pk‖ ^ 2 ≤ b := by
      have h1 : ‖pk - sstar‖ ≤ ‖x k - sstar‖ :=
        metricProj_norm_sub_le hS_ne hS_cl hS_cvx (x k) hsstar
      have h2 : ‖x k - sstar‖ ≤ ‖x₀ - sstar‖ :=
        halpernSeq_norm_sub_le (le_of_lt hc₀) hα_mem hdec hsstar k
      have h3 : ‖x₀ - pk‖ ≤ 2 * ‖x₀ - sstar‖ := by
        calc ‖x₀ - pk‖
            = ‖(x₀ - sstar) - (pk - sstar)‖ := by congr 1; abel
          _ ≤ ‖x₀ - sstar‖ + ‖pk - sstar‖ := norm_sub_le _ _
          _ ≤ 2 * ‖x₀ - sstar‖ := by linarith
      exact sq_le_sq' (by linarith [norm_nonneg (x₀ - pk), norm_nonneg (x₀ - sstar)]) h3
    have h1m_le : (1 - α k) * ‖x k - pk‖ ^ 2 ≤ ‖x k - pk‖ ^ 2 := by
      nlinarith [sq_nonneg ‖x k - pk‖, (hα_mem k).1]
    have hαb : α k * ‖x₀ - pk‖ ^ 2 ≤ α k * b :=
      mul_le_mul_of_nonneg_left hpk_bound (hα_mem k).1
    rw [hd_xk] at h1m_le hstep
    linarith
  have hd_sq_zero : Tendsto (fun k => (distToInter U (x k)) ^ 2) atTop (𝓝 0) := by
    refine tendsto_zero_of_subseq_implication
      (d := fun k => (distToInter U (x k)) ^ 2)
      (ν := fun k => c₀ * (1 - α k) * (maxViolation U (x k)) ^ 2)
      (σ := fun k => α k * b)
      (fun k => sq_nonneg _)
      (fun k => mul_nonneg (mul_nonneg (le_of_lt hc₀) (sub_nonneg.mpr (hα_mem k).2)) (sq_nonneg _))
      (fun k => mul_nonneg (hα_mem k).1 hb_nonneg)
      (by simpa using hα_zero.mul_const b)
      hd_rec
      ?_
    intro φ hφ_mono hν_sub
    -- Since α (φ k) → 0, eventually 1 - α (φ k) ≥ 1/2, so δ(x (φ k))^2 → 0, hence δ(x (φ k)) → 0.
    have hα_sub : Tendsto (fun k => α (φ k)) atTop (𝓝 0) :=
      hα_zero.comp hφ_mono.tendsto_atTop
    have hδ_sq_zero : Tendsto (fun k => (maxViolation U (x (φ k))) ^ 2) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have h1 : ∀ᶠ k in atTop, α (φ k) ≤ 1 / 2 :=
        hα_sub.eventually (Iic_mem_nhds (by norm_num))
      have h2 : ∀ᶠ k in atTop, c₀ * (1 - α (φ k)) * (maxViolation U (x (φ k))) ^ 2 < (c₀ / 2) * ε :=
        hν_sub.eventually (Iio_mem_nhds (mul_pos (half_pos hc₀) hε))
      have hcomb := h1.and h2
      rw [Filter.eventually_atTop] at hcomb
      obtain ⟨N, hN⟩ := hcomb
      refine ⟨N, fun k hk => ?_⟩
      obtain ⟨hαk, hνk⟩ := hN k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
      have hle : (c₀ / 2) * (maxViolation U (x (φ k))) ^ 2 ≤
          c₀ * (1 - α (φ k)) * (maxViolation U (x (φ k))) ^ 2 := by
        have : c₀ / 2 ≤ c₀ * (1 - α (φ k)) := by nlinarith
        exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
      have hlt : (c₀ / 2) * (maxViolation U (x (φ k))) ^ 2 < (c₀ / 2) * ε :=
        lt_of_le_of_lt hle hνk
      exact lt_of_mul_lt_mul_left hlt (le_of_lt (half_pos hc₀))
    have hδ_zero : Tendsto (fun k => maxViolation U (x (φ k))) atTop (𝓝 0) := by
      have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto.comp hδ_sq_zero)
      simp only [Function.comp_def, Real.sqrt_zero] at hsqrt
      exact hsqrt.congr (fun k => Real.sqrt_sq (maxViolation_nonneg U (x (φ k))))
    have hbdd_sub : Bornology.IsBounded (Set.range (fun k => x (φ k))) :=
      hbdd.subset (by rintro _ ⟨k, rfl⟩; exact ⟨φ k, rfl⟩)
    have hd_sub := tendsto_distToInter_of_bounded_of_maxViolation hU_cl hS_ne hbdd_sub hδ_zero
    have hsq := hd_sub.pow 2
    simpa [Function.comp_def] using hsq
  have hd_zero : Tendsto (fun k => distToInter U (x k)) atTop (𝓝 0) := by
    have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hd_sq_zero
    simp only [Function.comp_def, Real.sqrt_zero] at hsqrt
    exact hsqrt.congr (fun k => Real.sqrt_sq (distToInter_nonneg U (x k)))
  -- Step 2: Show ∀ ε > 0, ∀ᶠ k, ⟪x k - sstar, x₀ - sstar⟫ ≤ ε.
  have hinner_le : ∀ ε > 0, ∀ᶠ k in atTop, ⟪x k - sstar, x₀ - sstar⟫ ≤ ε := by
    intro ε hε
    by_contra hnot
    have hfreq : ∃ᶠ k in atTop, ε < ⟪x k - sstar, x₀ - sstar⟫ :=
      (Filter.not_eventually.mp hnot).mono (fun _ hk => not_le.mp hk)
    obtain ⟨φ, hφ_mono, hφ_gt⟩ := Filter.extraction_of_frequently_atTop hfreq
    have hcomp : IsCompact (closure (Set.range x)) := hbdd.isCompact_closure
    obtain ⟨x_bar, _, ψ, hψ_mono, hψ_tend⟩ :=
      hcomp.tendsto_subseq (fun k => subset_closure (Set.mem_range_self (φ k)))
    have hd_sub : Tendsto (fun k => distToInter U (x (φ (ψ k)))) atTop (𝓝 0) :=
      hd_zero.comp (hφ_mono.comp hψ_mono).tendsto_atTop
    have hd_lim : Tendsto (fun k => distToInter U (x (φ (ψ k)))) atTop (𝓝 (distToInter U x_bar)) :=
      (continuous_distToInter U).continuousAt.tendsto.comp hψ_tend
    have hd_bar0 : distToInter U x_bar = 0 := tendsto_nhds_unique hd_lim hd_sub
    have hxbar_mem : x_bar ∈ S := (distToInter_eq_zero_iff hS_ne hU_cl x_bar).mp hd_bar0
    have hproj_le : ⟪x_bar - sstar, x₀ - sstar⟫ ≤ 0 := by
      rw [real_inner_comm]
      exact metricProj_inner_le_zero hS_ne hS_cl hS_cvx x₀ x_bar hxbar_mem
    have hcont_inner : Continuous (fun y : E => ⟪y - sstar, x₀ - sstar⟫) :=
      (continuous_id.sub continuous_const).inner continuous_const
    have hinner_lim : Tendsto (fun k => ⟪x (φ (ψ k)) - sstar, x₀ - sstar⟫) atTop
        (𝓝 ⟪x_bar - sstar, x₀ - sstar⟫) :=
      hcont_inner.continuousAt.tendsto.comp hψ_tend
    have hge_ε : ε ≤ ⟪x_bar - sstar, x₀ - sstar⟫ :=
      ge_of_tendsto' hinner_lim (fun k => le_of_lt (hφ_gt (ψ k)))
    linarith
  -- Step 3: Apply Lemma 2.12 to d_k = ‖x_k - sstar‖^2, ν_k = α_k, σ_k = 2 ⟪x_{k+1} - sstar, x₀ - sstar⟫.
  have hnorm_sq_rec : ∀ k,
      ‖x (k + 1) - sstar‖ ^ 2 ≤
        (1 - α k) * ‖x k - sstar‖ ^ 2 + α k * (2 * ⟪x (k + 1) - sstar, x₀ - sstar⟫) := by
    intro k
    have h1 := halpernSeq_norm_sq_inner_step (le_of_lt hc₀) hdec hsstar k
    have hsq_le : (1 - α k) ^ 2 ≤ 1 - α k := by
      have h0 := (hα_mem k).1
      have h1' := (hα_mem k).2
      nlinarith
    have hmul : (1 - α k) ^ 2 * ‖x k - sstar‖ ^ 2 ≤ (1 - α k) * ‖x k - sstar‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
    linarith
  have hσ_le : ∀ ε > 0, ∀ᶠ k in atTop, 2 * ⟪x (k + 1) - sstar, x₀ - sstar⟫ ≤ ε := by
    intro ε hε
    have h1 : ∀ᶠ k in atTop, ⟪x (k + 1) - sstar, x₀ - sstar⟫ ≤ ε / 2 :=
      (tendsto_add_atTop_nat 1).eventually (hinner_le (ε / 2) (half_pos hε))
    filter_upwards [h1] with k hk using by linarith
  have hnorm_sq_zero : Tendsto (fun k => ‖x k - sstar‖ ^ 2) atTop (𝓝 0) :=
    limit_contraction_tendsto_zero
      (Filter.Eventually.of_forall (fun k => sq_nonneg _))
      (Filter.Eventually.of_forall hα_mem)
      hα_sum
      (Filter.Eventually.of_forall hnorm_sq_rec)
      hσ_le
  have hnorm_zero : Tendsto (fun k => ‖x k - sstar‖) atTop (𝓝 0) := by
    have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hnorm_sq_zero
    simp only [Function.comp_def, Real.sqrt_zero] at hsqrt
    exact hsqrt.congr (fun k => Real.sqrt_sq (norm_nonneg _))
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_zero

/-- **Theorem 3.2** (`thm:globalconv`, single-operator statement):
If `T` satisfies Assumption 2.3 (`LocalDecrease U T c₀`), then `halpernIter T α x₀ → P_S(x₀)`. -/
theorem halpernIter_tendsto_metricProj {U : Fin m → Set E}
    (hU_cl : ∀ i, IsClosed (U i)) (hU_cvx : ∀ i, Convex ℝ (U i))
    (hS_ne : (interSet U).Nonempty)
    {T : E → E} {α : ℕ → ℝ} {x₀ : E} {c₀ : ℝ}
    (hT : LocalDecrease U T c₀)
    (hα_mem : ∀ k, 0 ≤ α k ∧ α k ≤ 1)
    (hα_zero : Tendsto α atTop (𝓝 0))
    (hα_sum : Tendsto (fun N => ∑ k ∈ Finset.range N, α k) atTop atTop) :
    Tendsto (halpernIter T α x₀) atTop (𝓝 (metricProj (interSet U) x₀)) :=
  halpernSeq_tendsto_metricProj hU_cl hU_cvx hS_ne hT.1 (fun _ s hs => hT.2 s hs _)
    hα_mem hα_zero hα_sum

end GlobalConvergence

/-! ### Section 3.2: Explicit convergence rates under Hölder error bounds -/

section HolderRates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {m : ℕ}

/-- Algebraic helper relating `λ = 2 (γ⁻¹ - 1)` and `p = γ / (2 - γ)`. -/
lemma holder_exponent_eq {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    1 / (1 + 2 * (γ⁻¹ - 1)) = γ / (2 - γ) := by
  have hγne : γ ≠ 0 := ne_of_gt hγ0
  have h2γ : 2 - γ ≠ 0 := by linarith
  field_simp; ring

/-- Algebraic helper relating `1 / (2 γ⁻¹ - 1)` and `γ / (2 - γ)`. -/
lemma holder_p_eq {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    1 / (2 * γ⁻¹ - 1) = γ / (2 - γ) := by
  have hγne : γ ≠ 0 := ne_of_gt hγ0
  have h2γ : 2 - γ ≠ 0 := by linarith
  field_simp

/-- **Theorem 3.3** (`thm:rate-distance`, eventual upper bound form):
Under Assumption 2.3 (with `0 < c₀ ≤ 1`), Assumption 2.10 on `(α_k)`, and the `γ`-Hölder
error bound with `γ ∈ (0, 1]` and `c ≥ 1` along the iterates, for every `ε > 0`, eventually
`𝔇(x_k) / α_k^{γ/(2-γ)} ≤ (2 c^{2/γ} 𝔇(x₀) / c₀)^{γ/(2-γ)} + ε`. -/
theorem halpernSeq_dist_rate_eventually_le {U : Fin m → Set E}
    (hU_cl : ∀ i, IsClosed (U i)) (hU_cvx : ∀ i, Convex ℝ (U i))
    (hS_ne : (interSet U).Nonempty)
    {T : ℕ → E → E} {α : ℕ → ℝ} {x₀ : E} {c₀ γ c : ℝ}
    (hα : StepsizeSeq α)
    (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ 1)
    (hdec : ∀ k, ∀ s ∈ interSet U,
      ‖T k (halpernSeq T α x₀ k) - s‖ ^ 2 ≤
        ‖halpernSeq T α x₀ k - s‖ ^ 2 - c₀ * (maxViolation U (halpernSeq T α x₀ k)) ^ 2)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hc1 : 1 ≤ c)
    (heb : ∀ k, distToInter U (halpernSeq T α x₀ k) ≤ c * (maxViolation U (halpernSeq T α x₀ k)) ^ γ) :
    ∀ ε > 0, ∀ᶠ k in atTop,
      distToInter U (halpernSeq T α x₀ k) / (α k) ^ (γ / (2 - γ)) ≤
        (2 * c ^ (2 / γ) * distToInter U x₀ / c₀) ^ (γ / (2 - γ)) + ε := by
  set x := halpernSeq T α x₀
  set S := interSet U
  have hS_cl : IsClosed S := interSet_isClosed hU_cl
  have hS_cvx : Convex ℝ S := interSet_convex hU_cvx
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc1
  have hp_pos : 0 < γ / (2 - γ) := div_pos hγ0 (by linarith)
  by_cases hd0 : distToInter U x₀ = 0
  · -- Anchor x₀ ∈ S, so x_k = x₀ and 𝔇(x_k) = 0 for all k.
    have hx₀_mem : x₀ ∈ S := (distToInter_eq_zero_iff hS_ne hU_cl x₀).mp hd0
    have hα_mem : ∀ k, 0 ≤ α k ∧ α k ≤ 1 := fun k => ⟨le_of_lt (hα.pos k), hα.le_one k⟩
    intro ε hε
    apply Filter.Eventually.of_forall
    intro k
    have hxk : x k = x₀ := halpernSeq_eq_of_mem (le_of_lt hc₀_pos) hα_mem hdec hx₀_mem k
    rw [hxk, hd0, zero_div, mul_zero, zero_div, Real.zero_rpow (ne_of_gt hp_pos), zero_add]
    exact le_of_lt hε
  · have hd_pos : 0 < distToInter U x₀ :=
      lt_of_le_of_ne (distToInter_nonneg U x₀) (Ne.symm hd0)
    set lam := 2 * (γ⁻¹ - 1)
    set τ := c₀ / (2 * c ^ (2 / γ))
    have hlam : 0 ≤ lam := by
      simp only [lam]
      have : 1 ≤ γ⁻¹ := one_le_inv₀ hγ0 |>.mpr hγ1
      linarith
    have hc_rpow_ge1 : 1 ≤ c ^ (2 / γ) :=
      Real.one_le_rpow hc1 (div_nonneg zero_le_two (le_of_lt hγ0))
    have hτ0 : 0 < τ := div_pos hc₀_pos (mul_pos two_pos (Real.rpow_pos_of_pos hc_pos _))
    have hτ1 : τ ≤ 1 := by
      simp only [τ]
      rw [div_le_one (mul_pos two_pos (Real.rpow_pos_of_pos hc_pos _))]
      linarith
    -- Convexity of 𝔇 + Lemma 2.8 give the recursion of Lemma 2.13!
    have hrec : ∀ k,
        distToInter U (x (k + 1)) ≤
          α k * distToInter U x₀ +
            distToInter U (x k) * (1 - τ * (distToInter U (x k)) ^ lam) := by
      intro k
      have hcvx := (convexOn_infDist hS_ne hS_cl hS_cvx).2
        (Set.mem_univ x₀) (Set.mem_univ (T k (x k)))
        (le_of_lt (hα.pos k)) (sub_nonneg.mpr (hα.le_one k)) (add_sub_cancel (α k) 1)
      simp only [smul_eq_mul] at hcvx
      have hcontr := holder_eb_contraction hU_cl hU_cvx hS_ne hc₀_pos hγ0 hγ1 hc_pos
        (hdec k) (heb k)
      have h1m_le : (1 - α k) * distToInter U (T k (x k)) ≤ distToInter U (T k (x k)) := by
        nlinarith [distToInter_nonneg U (T k (x k)), hα.pos k]
      calc distToInter U (x (k + 1))
          ≤ α k * distToInter U x₀ + (1 - α k) * distToInter U (T k (x k)) := hcvx
        _ ≤ α k * distToInter U x₀ + distToInter U (T k (x k)) := by linarith
        _ ≤ α k * distToInter U x₀ +
              distToInter U (x k) * (1 - τ * (distToInter U (x k)) ^ lam) := by
            linarith [hcontr]
    have hord := order_recursion_eventually_le
      (fun k => distToInter_nonneg U (x k)) hα hd_pos hτ0 hτ1 hlam hrec
    have hexp : 1 / (1 + lam) = γ / (2 - γ) := holder_exponent_eq hγ0 hγ1
    have hMτ : distToInter U x₀ / τ = 2 * c ^ (2 / γ) * distToInter U x₀ / c₀ := by
      simp only [τ]
      have hc₀ne : c₀ ≠ 0 := ne_of_gt hc₀_pos
      have hcrne : c ^ (2 / γ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hc_pos _)
      field_simp
    simpa only [hexp, hMτ] using hord

/-- **Theorem 3.3** (`thm:rate-distance`, `limsup` form):
`limsup_k 𝔇(x_k) / α_k^{γ/(2-γ)} ≤ (2 c^{2/γ} 𝔇(x₀) / c₀)^{γ/(2-γ)}`. -/
theorem halpernSeq_dist_rate {U : Fin m → Set E}
    (hU_cl : ∀ i, IsClosed (U i)) (hU_cvx : ∀ i, Convex ℝ (U i))
    (hS_ne : (interSet U).Nonempty)
    {T : ℕ → E → E} {α : ℕ → ℝ} {x₀ : E} {c₀ γ c : ℝ}
    (hα : StepsizeSeq α)
    (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ 1)
    (hdec : ∀ k, ∀ s ∈ interSet U,
      ‖T k (halpernSeq T α x₀ k) - s‖ ^ 2 ≤
        ‖halpernSeq T α x₀ k - s‖ ^ 2 - c₀ * (maxViolation U (halpernSeq T α x₀ k)) ^ 2)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hc1 : 1 ≤ c)
    (heb : ∀ k, distToInter U (halpernSeq T α x₀ k) ≤ c * (maxViolation U (halpernSeq T α x₀ k)) ^ γ) :
    limsup (fun k => distToInter U (halpernSeq T α x₀ k) / (α k) ^ (γ / (2 - γ))) atTop ≤
      (2 * c ^ (2 / γ) * distToInter U x₀ / c₀) ^ (γ / (2 - γ)) := by
  have hev := halpernSeq_dist_rate_eventually_le hU_cl hU_cvx hS_ne hα hc₀_pos hc₀_le hdec
    hγ0 hγ1 hc1 heb
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop
      (fun k => distToInter U (halpernSeq T α x₀ k) / (α k) ^ (γ / (2 - γ))) := by
    refine ⟨0, fun a ha => ?_⟩
    rw [Filter.eventually_map] at ha
    obtain ⟨k, hk⟩ := ha.exists
    exact le_trans (div_nonneg (distToInter_nonneg U _)
      (le_of_lt (Real.rpow_pos_of_pos (hα.pos k) _))) hk
  apply le_of_forall_pos_le_add
  intro ε hε
  exact limsup_le_of_le hcobdd (hev ε hε)

/-- **Theorem 3.3** (`IsBigO` form): `𝔇(x_k) = O(α_k^{γ/(2-γ)})`. -/
theorem halpernSeq_dist_isBigO {U : Fin m → Set E}
    (hU_cl : ∀ i, IsClosed (U i)) (hU_cvx : ∀ i, Convex ℝ (U i))
    (hS_ne : (interSet U).Nonempty)
    {T : ℕ → E → E} {α : ℕ → ℝ} {x₀ : E} {c₀ γ c : ℝ}
    (hα : StepsizeSeq α)
    (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ 1)
    (hdec : ∀ k, ∀ s ∈ interSet U,
      ‖T k (halpernSeq T α x₀ k) - s‖ ^ 2 ≤
        ‖halpernSeq T α x₀ k - s‖ ^ 2 - c₀ * (maxViolation U (halpernSeq T α x₀ k)) ^ 2)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hc1 : 1 ≤ c)
    (heb : ∀ k, distToInter U (halpernSeq T α x₀ k) ≤ c * (maxViolation U (halpernSeq T α x₀ k)) ^ γ) :
    (fun k => distToInter U (halpernSeq T α x₀ k)) =O[atTop]
      (fun k => (α k) ^ (γ / (2 - γ))) := by
  have hev := halpernSeq_dist_rate_eventually_le hU_cl hU_cvx hS_ne hα hc₀_pos hc₀_le hdec
    hγ0 hγ1 hc1 heb 1 zero_lt_one
  rw [Asymptotics.isBigO_iff]
  refine ⟨(2 * c ^ (2 / γ) * distToInter U x₀ / c₀) ^ (γ / (2 - γ)) + 1, ?_⟩
  filter_upwards [hev] with k hk
  have hpos : 0 < (α k) ^ (γ / (2 - γ)) := Real.rpow_pos_of_pos (hα.pos k) _
  rw [Real.norm_of_nonneg (distToInter_nonneg U _), Real.norm_of_nonneg (le_of_lt hpos)]
  exact (div_le_iff₀ hpos).mp hk

/-- **Theorem 3.4** (`thm:rate-norm`, eventual upper bound form):
Under the hypotheses of Theorem 3.3, with `L := limsup (1/α_{k+1} - 1/α_k)`, for every `ε > 0`,
eventually `‖x_k - P_S(x₀)‖ / α_k^{γ/(4-2γ)} ≤ C_rate + ε`. -/
theorem halpernSeq_norm_rate_eventually_le {U : Fin m → Set E}
    (hU_cl : ∀ i, IsClosed (U i)) (hU_cvx : ∀ i, Convex ℝ (U i))
    (hS_ne : (interSet U).Nonempty)
    {T : ℕ → E → E} {α : ℕ → ℝ} {x₀ : E} {c₀ γ c : ℝ}
    (hα : StepsizeSeq α)
    (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ 1)
    (hdec : ∀ k, ∀ s ∈ interSet U,
      ‖T k (halpernSeq T α x₀ k) - s‖ ^ 2 ≤
        ‖halpernSeq T α x₀ k - s‖ ^ 2 - c₀ * (maxViolation U (halpernSeq T α x₀ k)) ^ 2)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hc1 : 1 ≤ c)
    (heb : ∀ k, distToInter U (halpernSeq T α x₀ k) ≤ c * (maxViolation U (halpernSeq T α x₀ k)) ^ γ) :
    let L := limsup (fun k => 1 / α (k + 1) - 1 / α k) atTop
    ∀ ε > 0, ∀ᶠ k in atTop,
      ‖halpernSeq T α x₀ k - metricProj (interSet U) x₀‖ / (α k) ^ (γ / (4 - 2 * γ)) ≤
        c₀ ^ (-(γ / (4 - 2 * γ))) /
          (2 - (1 / (2 * γ⁻¹ - 1)) * L) ^ ((1 : ℝ) / 2) *
          (2 * c * distToInter U x₀) ^ (1 / (2 - γ)) + ε := by
  intro L
  set x := halpernSeq T α x₀
  set S := interSet U
  have hS_cl : IsClosed S := interSet_isClosed hU_cl
  have hS_cvx : Convex ℝ S := interSet_convex hU_cvx
  set sstar := metricProj S x₀
  have hsstar : sstar ∈ S := metricProj_mem hS_ne hS_cl hS_cvx x₀
  have hd0_eq : ‖x₀ - sstar‖ = distToInter U x₀ :=
    metricProj_norm_eq_infDist hS_ne hS_cl hS_cvx x₀
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc1
  set p := γ / (2 - γ)
  have hp_eq : 1 / (2 * γ⁻¹ - 1) = p := holder_p_eq hγ0 hγ1
  have hp0 : 0 < p := div_pos hγ0 (by linarith)
  have hp1 : p ≤ 1 := by
    simp only [p]
    rw [div_le_one (by linarith)]
    linarith
  have hp_half : p / 2 = γ / (4 - 2 * γ) := by
    simp only [p, div_div]
    congr 1; ring
  set u := 2 - p * L
  have hL_nonneg : 0 ≤ L := hα.inv_diff_limsup_nonneg
  have hL_lt2 : L < 2 := hα.inv_diff_limsup_lt_two
  have hu_pos : 0 < u := by
    simp only [u]
    have : p * L < 1 * 2 := by nlinarith
    linarith
  by_cases hd0 : distToInter U x₀ = 0
  · have hx₀_mem : x₀ ∈ S := (distToInter_eq_zero_iff hS_ne hU_cl x₀).mp hd0
    have hα_mem : ∀ k, 0 ≤ α k ∧ α k ≤ 1 := fun k => ⟨le_of_lt (hα.pos k), hα.le_one k⟩
    have hsstar_eq : sstar = x₀ := metricProj_eq_self hS_cl hS_cvx hx₀_mem
    intro ε hε
    apply Filter.Eventually.of_forall
    intro k
    have hxk : x k = x₀ := halpernSeq_eq_of_mem (le_of_lt hc₀_pos) hα_mem hdec hx₀_mem k
    have h12γ : (1 : ℝ) / (2 - γ) ≠ 0 := ne_of_gt (div_pos zero_lt_one (by linarith))
    rw [hxk, hsstar_eq, sub_self, norm_zero, zero_div, hd0, mul_zero,
      Real.zero_rpow h12γ, mul_zero, zero_add]
    exact le_of_lt hε
  · have hd0_pos : 0 < distToInter U x₀ :=
      lt_of_le_of_ne (distToInter_nonneg U x₀) (Ne.symm hd0)
    -- Step 1: Derive eq. (3.12) and eq. (3.13) for z k := ‖x k - sstar‖^2 / (α k)^p
    let Gseq : ℕ → ℝ := fun k => distToInter U (x k) / (α k) ^ p
    let z : ℕ → ℝ := fun k => ‖x k - sstar‖ ^ 2 / (α k) ^ p
    have hz_nonneg : ∀ k, 0 ≤ z k := fun k =>
      div_nonneg (sq_nonneg _) (le_of_lt (Real.rpow_pos_of_pos (hα.pos k) p))
    have hz_rec : ∀ k,
        z (k + 1) ≤ (1 - α k) ^ 2 * ((α k) ^ p / (α (k + 1)) ^ p) * z k +
          α k * (2 * Gseq (k + 1) * distToInter U x₀) := by
      intro k
      have h1 := halpernSeq_norm_sq_inner_step (le_of_lt hc₀_pos) hdec hsstar k
      set sk1 := metricProj S (x (k + 1))
      have hsk1 : sk1 ∈ S := metricProj_mem hS_ne hS_cl hS_cvx (x (k + 1))
      have hproj_le : ⟪sk1 - sstar, x₀ - sstar⟫ ≤ 0 := by
        rw [real_inner_comm]
        exact metricProj_inner_le_zero hS_ne hS_cl hS_cvx x₀ sk1 hsk1
      have hinner_bound : ⟪x (k + 1) - sstar, x₀ - sstar⟫ ≤
          distToInter U (x (k + 1)) * distToInter U x₀ := by
        have hsplit : x (k + 1) - sstar = (x (k + 1) - sk1) + (sk1 - sstar) := by abel
        rw [hsplit, inner_add_left]
        have hcs : ⟪x (k + 1) - sk1, x₀ - sstar⟫ ≤ distToInter U (x (k + 1)) * distToInter U x₀ := by
          have h0 := real_inner_le_norm (x (k + 1) - sk1) (x₀ - sstar)
          rw [metricProj_norm_eq_infDist hS_ne hS_cl hS_cvx (x (k + 1)), hd0_eq] at h0
          exact h0
        linarith
      have hstep : ‖x (k + 1) - sstar‖ ^ 2 ≤
          (1 - α k) ^ 2 * ‖x k - sstar‖ ^ 2 +
            2 * α k * (distToInter U (x (k + 1)) * distToInter U x₀) := by
        have hmul := mul_le_mul_of_nonneg_left hinner_bound (mul_nonneg zero_le_two (le_of_lt (hα.pos k)))
        linarith
      have hpos_next : 0 < (α (k + 1)) ^ p := Real.rpow_pos_of_pos (hα.pos (k + 1)) p
      have hdiv := div_le_div_of_nonneg_right hstep (le_of_lt hpos_next)
      have hne_k : (α k) ^ p ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (hα.pos k) p)
      have hne_next : (α (k + 1)) ^ p ≠ 0 := ne_of_gt hpos_next
      have heq : ((1 - α k) ^ 2 * ‖x k - sstar‖ ^ 2 +
            2 * α k * (distToInter U (x (k + 1)) * distToInter U x₀)) / (α (k + 1)) ^ p =
          (1 - α k) ^ 2 * ((α k) ^ p / (α (k + 1)) ^ p) * z k +
            α k * (2 * Gseq (k + 1) * distToInter U x₀) := by
        simp only [z, Gseq]
        field_simp
      rwa [heq] at hdiv
    -- Step 2: For any η ∈ (0, u) and any G > B, eventually z k ≤ 2 G d₀ / η + δ.
    set B := (2 * c ^ (2 / γ) * distToInter U x₀ / c₀) ^ p
    have hB_pos : 0 < B :=
      Real.rpow_pos_of_pos (div_pos (mul_pos (mul_pos two_pos (Real.rpow_pos_of_pos hc_pos _)) hd0_pos) hc₀_pos) p
    have hz_bound_param : ∀ {η G δ : ℝ}, 0 < η → η < u → B < G → 0 < δ →
        ∀ᶠ k in atTop, z k ≤ 2 * G * distToInter U x₀ / η + δ := by
      intro η G δ hη0 hηu hBG hδ
      have hcontr := hα.weighted_contraction hp0 hp1 hη0 (by simpa only [hp_eq] using hηu)
      have hG_ev : ∀ᶠ k in atTop, Gseq (k + 1) ≤ G := by
        have h1 := halpernSeq_dist_rate_eventually_le hU_cl hU_cvx hS_ne hα hc₀_pos hc₀_le hdec
          hγ0 hγ1 hc1 heb (G - B) (sub_pos.mpr hBG)
        have h2 := (tendsto_add_atTop_nat 1).eventually h1
        filter_upwards [h2] with k hk
        simpa only [Gseq, B, p, x, add_sub_cancel] using hk
      have hrec_ev : ∀ᶠ k in atTop,
          (z (k + 1) - 2 * G * distToInter U x₀ / η) ≤
            (1 - η * α k) * (z k - 2 * G * distToInter U x₀ / η) + (η * α k) * 0 := by
        filter_upwards [hcontr, hG_ev] with k hck hGk
        have h1 := hz_rec k
        have h2 : (1 - α k) ^ 2 * ((α k) ^ p / (α (k + 1)) ^ p) * z k ≤
            (1 - η * α k) * z k :=
          mul_le_mul_of_nonneg_right hck (hz_nonneg k)
        have h3 : α k * (2 * Gseq (k + 1) * distToInter U x₀) ≤
            α k * (2 * G * distToInter U x₀) := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt (hα.pos k))
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGk zero_le_two)
            (le_of_lt hd0_pos)
        have h4 : α k * (2 * G * distToInter U x₀) =
            (η * α k) * (2 * G * distToInter U x₀ / η) := by
          have hηne : η ≠ 0 := ne_of_gt hη0
          field_simp
        linarith
      have hν_bounds : ∀ᶠ k in atTop, 0 ≤ η * α k ∧ η * α k ≤ 1 := by
        have hlim : Tendsto (fun k => η * α k) atTop (𝓝 0) := by
          simpa using hα.tendsto_zero.const_mul η
        have hle1 : ∀ᶠ k in atTop, η * α k ≤ 1 := hlim.eventually (Iic_mem_nhds zero_lt_one)
        filter_upwards [hle1] with k hk
        exact ⟨mul_nonneg (le_of_lt hη0) (le_of_lt (hα.pos k)), hk⟩
      have hν_sum : Tendsto (fun N => ∑ k ∈ Finset.range N, η * α k) atTop atTop := by
        have h1 := Filter.Tendsto.const_mul_atTop hη0 hα.sum_tendsto_atTop
        simpa [Finset.mul_sum] using h1
      have hlim : ∀ᶠ k in atTop, z k - 2 * G * distToInter U x₀ / η ≤ δ :=
        limit_contraction (d := fun k => z k - 2 * G * distToInter U x₀ / η)
          hν_bounds hν_sum hrec_ev
          (fun e he => Filter.Eventually.of_forall (fun _ => le_of_lt he)) δ hδ
      filter_upwards [hlim] with k hk using by linarith
    -- Step 3: Pass to the tight constant Rsq = (2 d₀ / u) * B and simplify to Crate^2!
    set Rsq := (2 * distToInter U x₀ / u) * B
    set Crate := c₀ ^ (-(γ / (4 - 2 * γ))) / u ^ ((1 : ℝ) / 2) *
      (2 * c * distToInter U x₀) ^ (1 / (2 - γ))
    have hCrate_pos : 0 < Crate := by
      apply mul_pos
      · exact div_pos (Real.rpow_pos_of_pos hc₀_pos _) (Real.rpow_pos_of_pos hu_pos _)
      · exact Real.rpow_pos_of_pos (mul_pos (mul_pos two_pos hc_pos) hd0_pos) _
    have hCrate_sq : Crate ^ 2 = Rsq := by
      have h2mγ : 0 < 2 - γ := by linarith
      have h4m2γ : 4 - 2 * γ = 2 * (2 - γ) := by ring
      have h1p : 1 + p = 2 / (2 - γ) := by
        simp only [p]; field_simp; ring
      have hc_exp : (2 / γ) * p = 2 / (2 - γ) := by
        simp only [p]; have hγne : γ ≠ 0 := ne_of_gt hγ0; field_simp
      have hRsq_rew : Rsq =
          c₀ ^ (-p) / u * (2 * c * distToInter U x₀) ^ (2 / (2 - γ)) := by
        simp only [Rsq, B]
        rw [Real.div_rpow (mul_nonneg (mul_nonneg zero_le_two (le_of_lt (Real.rpow_pos_of_pos hc_pos _)))
              (le_of_lt hd0_pos)) (le_of_lt hc₀_pos) p,
            Real.mul_rpow (mul_nonneg zero_le_two (le_of_lt (Real.rpow_pos_of_pos hc_pos _)))
              (le_of_lt hd0_pos),
            Real.mul_rpow zero_le_two (le_of_lt (Real.rpow_pos_of_pos hc_pos _)),
            ← Real.rpow_mul (le_of_lt hc_pos), hc_exp,
            Real.mul_rpow (mul_nonneg zero_le_two (le_of_lt hc_pos)) (le_of_lt hd0_pos),
            Real.mul_rpow zero_le_two (le_of_lt hc_pos),
            Real.rpow_neg (le_of_lt hc₀_pos)]
        have h2pow : (2 : ℝ) * (2 : ℝ) ^ p = (2 : ℝ) ^ (2 / (2 - γ)) := by
          rw [← h1p, Real.rpow_add two_pos, Real.rpow_one]
        have hdpow : distToInter U x₀ * (distToInter U x₀) ^ p =
            (distToInter U x₀) ^ (2 / (2 - γ)) := by
          rw [← h1p, Real.rpow_add hd0_pos, Real.rpow_one]
        have hune : u ≠ 0 := ne_of_gt hu_pos
        have hc0ne : c₀ ^ p ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hc₀_pos p)
        calc 2 * distToInter U x₀ / u *
              (2 ^ p * c ^ (2 / (2 - γ)) * (distToInter U x₀) ^ p / c₀ ^ p)
            = (c₀ ^ p)⁻¹ / u *
                ((2 * 2 ^ p) * c ^ (2 / (2 - γ)) * (distToInter U x₀ * (distToInter U x₀) ^ p)) := by
              field_simp
          _ = (c₀ ^ p)⁻¹ / u *
                (2 ^ (2 / (2 - γ)) * c ^ (2 / (2 - γ)) * (distToInter U x₀) ^ (2 / (2 - γ))) := by
              rw [h2pow, hdpow]
      rw [hRsq_rew]
      simp only [Crate]
      rw [mul_pow, div_pow, ← Real.rpow_natCast (c₀ ^ _), ← Real.rpow_mul (le_of_lt hc₀_pos),
        ← Real.rpow_natCast (u ^ _), ← Real.rpow_mul (le_of_lt hu_pos),
        ← Real.rpow_natCast ((2 * c * distToInter U x₀) ^ _),
        ← Real.rpow_mul (le_of_lt (mul_pos (mul_pos two_pos hc_pos) hd0_pos))]
      have he1 : -(γ / (4 - 2 * γ)) * (2 : ℕ) = -p := by
        rw [← hp_half]; push_cast; ring
      have he2 : ((1 : ℝ) / 2) * (2 : ℕ) = 1 := by norm_num
      have he3 : (1 / (2 - γ)) * (2 : ℕ) = 2 / (2 - γ) := by
        simp only [Nat.cast_ofNat]; ring
      rw [he1, he2, he3, Real.rpow_one]
    -- Show ∀ δ > 0, ∀ᶠ k, z k ≤ Rsq + δ
    have hz_ev : ∀ δ > 0, ∀ᶠ k in atTop, z k ≤ Rsq + δ := by
      intro δ hδ
      -- Continuous dependence of 2 G d₀ / η at (η, G) = (u, B):
      -- Choose η ∈ (0, u) and G > B with 2 G d₀ / η < Rsq + δ / 2.
      have hcont : ContinuousAt (fun q : ℝ × ℝ => 2 * q.2 * distToInter U x₀ / q.1) (u, B) :=
        ((continuous_const.mul continuous_snd).mul continuous_const).continuousAt.div
          continuous_fst.continuousAt (ne_of_gt hu_pos)
      have hval : 2 * B * distToInter U x₀ / u = Rsq := by simp only [Rsq]; ring
      have hopen : ∀ᶠ q : ℝ × ℝ in 𝓝 (u, B),
          2 * q.2 * distToInter U x₀ / q.1 < Rsq + δ / 2 :=
        hcont.eventually (Iio_mem_nhds (by linarith [hval]))
      rw [nhds_prod_eq, Filter.eventually_prod_iff] at hopen
      obtain ⟨P, hP, Q, hQ, hPQ⟩ := hopen
      rw [Metric.eventually_nhds_iff] at hP hQ
      obtain ⟨r₁, hr₁, hPr⟩ := hP
      obtain ⟨r₂, hr₂, hQr⟩ := hQ
      set η := u - min (u / 2) (r₁ / 2)
      set G := B + r₂ / 2
      have hη0 : 0 < η := by
        have : min (u / 2) (r₁ / 2) ≤ u / 2 := min_le_left _ _
        linarith
      have hηu : η < u := by
        have : 0 < min (u / 2) (r₁ / 2) := lt_min (half_pos hu_pos) (half_pos hr₁)
        linarith
      have hBG : B < G := show B < B + r₂ / 2 by linarith
      have hPη : P η := hPr (by
        rw [Real.dist_eq, show η - u = -min (u / 2) (r₁ / 2) by ring, abs_neg,
          abs_of_pos (lt_min (half_pos hu_pos) (half_pos hr₁))]
        exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₁))
      have hQG : Q G := hQr (by
        rw [Real.dist_eq, show G - B = r₂ / 2 by ring, abs_of_pos (half_pos hr₂)]
        exact half_lt_self hr₂)
      have hlt := hPQ hPη hQG
      filter_upwards [hz_bound_param hη0 hηu hBG (half_pos hδ)] with k hk
      linarith
    -- Take square roots to get ‖x_k - sstar‖ / (α k)^{p/2} ≤ Crate + ε!
    intro ε hε
    set δ := (Crate + ε) ^ 2 - Rsq
    have hδ_pos : 0 < δ := by
      simp only [δ, ← hCrate_sq]
      nlinarith
    filter_upwards [hz_ev δ hδ_pos] with k hk
    have hsq_eq : (‖x k - sstar‖ / (α k) ^ (γ / (4 - 2 * γ))) ^ 2 = z k := by
      simp only [z, ← hp_half]
      rw [div_pow, ← Real.rpow_natCast ((α k) ^ (p / 2)),
        ← Real.rpow_mul (le_of_lt (hα.pos k))]
      have : (p / 2) * (2 : ℕ) = p := by push_cast; ring
      rw [this]
    have hsq_le : (‖x k - sstar‖ / (α k) ^ (γ / (4 - 2 * γ))) ^ 2 ≤ (Crate + ε) ^ 2 := by
      rw [hsq_eq]
      have : Rsq + δ = (Crate + ε) ^ 2 := by simp only [δ]; ring
      linarith
    have hlhs_nn : 0 ≤ ‖x k - sstar‖ / (α k) ^ (γ / (4 - 2 * γ)) :=
      div_nonneg (norm_nonneg _) (le_of_lt (Real.rpow_pos_of_pos (hα.pos k) _))
    have hrhs_nn : 0 ≤ Crate + ε := by linarith
    have hfinal : ‖x k - sstar‖ / (α k) ^ (γ / (4 - 2 * γ)) ≤ Crate + ε := by nlinarith
    simpa only [Crate, u, hp_eq] using hfinal

/-- **Theorem 3.4** (`thm:rate-norm`, `limsup` form):
`limsup_k ‖x_k - P_S(x₀)‖ / α_k^{γ/(4-2γ)} ≤ c₀^{-γ/(4-2γ)} / (2 - (1/(2γ⁻¹-1)) L)^{1/2} * (2 c 𝔇(x₀))^{1/(2-γ)}`. -/
theorem halpernSeq_norm_rate {U : Fin m → Set E}
    (hU_cl : ∀ i, IsClosed (U i)) (hU_cvx : ∀ i, Convex ℝ (U i))
    (hS_ne : (interSet U).Nonempty)
    {T : ℕ → E → E} {α : ℕ → ℝ} {x₀ : E} {c₀ γ c : ℝ}
    (hα : StepsizeSeq α)
    (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ 1)
    (hdec : ∀ k, ∀ s ∈ interSet U,
      ‖T k (halpernSeq T α x₀ k) - s‖ ^ 2 ≤
        ‖halpernSeq T α x₀ k - s‖ ^ 2 - c₀ * (maxViolation U (halpernSeq T α x₀ k)) ^ 2)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hc1 : 1 ≤ c)
    (heb : ∀ k, distToInter U (halpernSeq T α x₀ k) ≤ c * (maxViolation U (halpernSeq T α x₀ k)) ^ γ) :
    let L := limsup (fun k => 1 / α (k + 1) - 1 / α k) atTop
    limsup (fun k => ‖halpernSeq T α x₀ k - metricProj (interSet U) x₀‖ /
        (α k) ^ (γ / (4 - 2 * γ))) atTop ≤
      c₀ ^ (-(γ / (4 - 2 * γ))) /
        (2 - (1 / (2 * γ⁻¹ - 1)) * L) ^ ((1 : ℝ) / 2) *
        (2 * c * distToInter U x₀) ^ (1 / (2 - γ)) := by
  intro L
  have hev := halpernSeq_norm_rate_eventually_le hU_cl hU_cvx hS_ne hα hc₀_pos hc₀_le hdec
    hγ0 hγ1 hc1 heb
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop
      (fun k => ‖halpernSeq T α x₀ k - metricProj (interSet U) x₀‖ /
        (α k) ^ (γ / (4 - 2 * γ))) := by
    refine ⟨0, fun a ha => ?_⟩
    rw [Filter.eventually_map] at ha
    obtain ⟨k, hk⟩ := ha.exists
    exact le_trans (div_nonneg (norm_nonneg _)
      (le_of_lt (Real.rpow_pos_of_pos (hα.pos k) _))) hk
  apply le_of_forall_pos_le_add
  intro ε hε
  exact limsup_le_of_le hcobdd (hev ε hε)

/-- **Theorem 3.4** (`IsBigO` form): `‖x_k - P_S(x₀)‖ = O(α_k^{γ/(4-2γ)})`. -/
theorem halpernSeq_norm_isBigO {U : Fin m → Set E}
    (hU_cl : ∀ i, IsClosed (U i)) (hU_cvx : ∀ i, Convex ℝ (U i))
    (hS_ne : (interSet U).Nonempty)
    {T : ℕ → E → E} {α : ℕ → ℝ} {x₀ : E} {c₀ γ c : ℝ}
    (hα : StepsizeSeq α)
    (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ 1)
    (hdec : ∀ k, ∀ s ∈ interSet U,
      ‖T k (halpernSeq T α x₀ k) - s‖ ^ 2 ≤
        ‖halpernSeq T α x₀ k - s‖ ^ 2 - c₀ * (maxViolation U (halpernSeq T α x₀ k)) ^ 2)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hc1 : 1 ≤ c)
    (heb : ∀ k, distToInter U (halpernSeq T α x₀ k) ≤ c * (maxViolation U (halpernSeq T α x₀ k)) ^ γ) :
    (fun k => ‖halpernSeq T α x₀ k - metricProj (interSet U) x₀‖) =O[atTop]
      (fun k => (α k) ^ (γ / (4 - 2 * γ))) := by
  have hev := halpernSeq_norm_rate_eventually_le hU_cl hU_cvx hS_ne hα hc₀_pos hc₀_le hdec
    hγ0 hγ1 hc1 heb 1 zero_lt_one
  rw [Asymptotics.isBigO_iff]
  refine ⟨c₀ ^ (-(γ / (4 - 2 * γ))) /
    (2 - (1 / (2 * γ⁻¹ - 1)) * limsup (fun k => 1 / α (k + 1) - 1 / α k) atTop) ^ ((1 : ℝ) / 2) *
    (2 * c * distToInter U x₀) ^ (1 / (2 - γ)) + 1, ?_⟩
  filter_upwards [hev] with k hk
  have hpos : 0 < (α k) ^ (γ / (4 - 2 * γ)) := Real.rpow_pos_of_pos (hα.pos k) _
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (le_of_lt hpos)]
  exact (div_le_iff₀ hpos).mp hk

/-- Single-operator specialization of **Theorem 3.3** using `HolderRegular` (Definition 2.7)
in a finite-dimensional real inner product space. -/
theorem halpernIter_dist_isBigO_of_holderRegular [FiniteDimensional ℝ E] {U : Fin m → Set E}
    (hU_cl : ∀ i, IsClosed (U i)) (hU_cvx : ∀ i, Convex ℝ (U i))
    (hS_ne : (interSet U).Nonempty)
    {T : E → E} {α : ℕ → ℝ} {x₀ : E} {c₀ γ : ℝ}
    (hα : StepsizeSeq α)
    (hT : LocalDecrease U T c₀) (hc₀_le : c₀ ≤ 1)
    (hreg : HolderRegular U γ) :
    (fun k => distToInter U (halpernIter T α x₀ k)) =O[atTop]
      (fun k => (α k) ^ (γ / (2 - γ))) := by
  have ⟨s, hs⟩ := hS_ne
  have hK : IsCompact (Metric.closedBall s ‖x₀ - s‖) := isCompact_closedBall s ‖x₀ - s‖
  obtain ⟨c, hc1, hγ0, hγ1, _, hbound⟩ := hreg.errorBoundOn_ge_one hK
  have hα_mem : ∀ k, 0 ≤ α k ∧ α k ≤ 1 := fun k => ⟨le_of_lt (hα.pos k), hα.le_one k⟩
  have heb : ∀ k, distToInter U (halpernIter T α x₀ k) ≤
      c * (maxViolation U (halpernIter T α x₀ k)) ^ γ := by
    intro k
    apply hbound
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact halpernSeq_norm_sub_le (le_of_lt hT.1) hα_mem (fun _ s' hs' => hT.2 s' hs' _) hs k
  exact halpernSeq_dist_isBigO hU_cl hU_cvx hS_ne hα hT.1 hc₀_le
    (fun _ s' hs' => hT.2 s' hs' _) hγ0 hγ1 hc1 heb

/-- Single-operator specialization of **Theorem 3.4** using `HolderRegular` (Definition 2.7)
in a finite-dimensional real inner product space. -/
theorem halpernIter_norm_isBigO_of_holderRegular [FiniteDimensional ℝ E] {U : Fin m → Set E}
    (hU_cl : ∀ i, IsClosed (U i)) (hU_cvx : ∀ i, Convex ℝ (U i))
    (hS_ne : (interSet U).Nonempty)
    {T : E → E} {α : ℕ → ℝ} {x₀ : E} {c₀ γ : ℝ}
    (hα : StepsizeSeq α)
    (hT : LocalDecrease U T c₀) (hc₀_le : c₀ ≤ 1)
    (hreg : HolderRegular U γ) :
    (fun k => ‖halpernIter T α x₀ k - metricProj (interSet U) x₀‖) =O[atTop]
      (fun k => (α k) ^ (γ / (4 - 2 * γ))) := by
  have ⟨s, hs⟩ := hS_ne
  have hK : IsCompact (Metric.closedBall s ‖x₀ - s‖) := isCompact_closedBall s ‖x₀ - s‖
  obtain ⟨c, hc1, hγ0, hγ1, _, hbound⟩ := hreg.errorBoundOn_ge_one hK
  have hα_mem : ∀ k, 0 ≤ α k ∧ α k ≤ 1 := fun k => ⟨le_of_lt (hα.pos k), hα.le_one k⟩
  have heb : ∀ k, distToInter U (halpernIter T α x₀ k) ≤
      c * (maxViolation U (halpernIter T α x₀ k)) ^ γ := by
    intro k
    apply hbound
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact halpernSeq_norm_sub_le (le_of_lt hT.1) hα_mem (fun _ s' hs' => hT.2 s' hs' _) hs k
  exact halpernSeq_norm_isBigO hU_cl hU_cvx hS_ne hα hT.1 hc₀_le
    (fun _ s' hs' => hT.2 s' hs' _) hγ0 hγ1 hc1 heb

/-! ### Corollary 3.5 (Linear regularity / Slater case `γ = 1`) -/

/-- **Corollary 3.5** (`cor:rate-norm-gamma1`):
Under linear regularity (`γ = 1`),
`limsup_k ‖x_k - P_S(x₀)‖ / α_k^{1/2} ≤ (2 c 𝔇(x₀) / √c₀) * (2 - L)^{-1/2}`. -/
theorem halpernSeq_norm_rate_linear {U : Fin m → Set E}
    (hU_cl : ∀ i, IsClosed (U i)) (hU_cvx : ∀ i, Convex ℝ (U i))
    (hS_ne : (interSet U).Nonempty)
    {T : ℕ → E → E} {α : ℕ → ℝ} {x₀ : E} {c₀ c : ℝ}
    (hα : StepsizeSeq α)
    (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ 1)
    (hdec : ∀ k, ∀ s ∈ interSet U,
      ‖T k (halpernSeq T α x₀ k) - s‖ ^ 2 ≤
        ‖halpernSeq T α x₀ k - s‖ ^ 2 - c₀ * (maxViolation U (halpernSeq T α x₀ k)) ^ 2)
    (hc1 : 1 ≤ c)
    (heb : ∀ k, distToInter U (halpernSeq T α x₀ k) ≤ c * maxViolation U (halpernSeq T α x₀ k)) :
    let L := limsup (fun k => 1 / α (k + 1) - 1 / α k) atTop
    limsup (fun k => ‖halpernSeq T α x₀ k - metricProj (interSet U) x₀‖ /
        (α k) ^ ((1 : ℝ) / 2)) atTop ≤
      (2 * c * distToInter U x₀ / Real.sqrt c₀) * (2 - L) ^ (-((1 : ℝ) / 2)) := by
  intro L
  have heb' : ∀ k, distToInter U (halpernSeq T α x₀ k) ≤
      c * (maxViolation U (halpernSeq T α x₀ k)) ^ (1 : ℝ) := by
    intro k; simpa only [Real.rpow_one] using heb k
  have h := halpernSeq_norm_rate hU_cl hU_cvx hS_ne hα hc₀_pos hc₀_le hdec
    zero_lt_one le_rfl hc1 heb'
  have hL2 : 0 < 2 - L := by linarith [hα.inv_diff_limsup_lt_two]
  have heq_exp : (1 : ℝ) / (4 - 2 * 1) = (1 : ℝ) / 2 := by norm_num
  have heq_rhs :
      c₀ ^ (-((1 : ℝ) / (4 - 2 * 1))) /
        (2 - (1 / (2 * (1 : ℝ)⁻¹ - 1)) * L) ^ ((1 : ℝ) / 2) *
        (2 * c * distToInter U x₀) ^ (1 / (2 - (1 : ℝ))) =
      (2 * c * distToInter U x₀ / Real.sqrt c₀) * (2 - L) ^ (-((1 : ℝ) / 2)) := by
    rw [heq_exp, Real.rpow_neg (le_of_lt hc₀_pos), ← Real.sqrt_eq_rpow,
      Real.rpow_neg (le_of_lt hL2)]
    norm_num
    ring
  change limsup (fun k => ‖halpernSeq T α x₀ k - metricProj (interSet U) x₀‖ /
      (α k) ^ ((1 : ℝ) / (4 - 2 * 1))) atTop ≤
    c₀ ^ (-((1 : ℝ) / (4 - 2 * 1))) /
      (2 - (1 / (2 * (1 : ℝ)⁻¹ - 1)) * L) ^ ((1 : ℝ) / 2) *
      (2 * c * distToInter U x₀) ^ (1 / (2 - (1 : ℝ))) at h
  rwa [heq_rhs, heq_exp] at h

/-- **Corollary 3.5** (`IsBigO` form): under linear regularity (`γ = 1`),
`‖x_k - P_S(x₀)‖ = O(α_k^{1/2})`. -/
theorem halpernSeq_norm_isBigO_linear {U : Fin m → Set E}
    (hU_cl : ∀ i, IsClosed (U i)) (hU_cvx : ∀ i, Convex ℝ (U i))
    (hS_ne : (interSet U).Nonempty)
    {T : ℕ → E → E} {α : ℕ → ℝ} {x₀ : E} {c₀ c : ℝ}
    (hα : StepsizeSeq α)
    (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ 1)
    (hdec : ∀ k, ∀ s ∈ interSet U,
      ‖T k (halpernSeq T α x₀ k) - s‖ ^ 2 ≤
        ‖halpernSeq T α x₀ k - s‖ ^ 2 - c₀ * (maxViolation U (halpernSeq T α x₀ k)) ^ 2)
    (hc1 : 1 ≤ c)
    (heb : ∀ k, distToInter U (halpernSeq T α x₀ k) ≤ c * maxViolation U (halpernSeq T α x₀ k)) :
    (fun k => ‖halpernSeq T α x₀ k - metricProj (interSet U) x₀‖) =O[atTop]
      (fun k => (α k) ^ ((1 : ℝ) / 2)) := by
  have heb' : ∀ k, distToInter U (halpernSeq T α x₀ k) ≤
      c * (maxViolation U (halpernSeq T α x₀ k)) ^ (1 : ℝ) := by
    intro k; simpa only [Real.rpow_one] using heb k
  have h := halpernSeq_norm_isBigO hU_cl hU_cvx hS_ne hα hc₀_pos hc₀_le hdec
    zero_lt_one le_rfl hc1 heb'
  have heq : (1 : ℝ) / (4 - 2 * 1) = (1 : ℝ) / 2 := by norm_num
  simpa only [heq] using h

/-! ### Corollary 3.6 (Harmonic stepsizes & iteration complexity) and Remark 3.7 -/

/-- Harmonic stepsize family `α_k = 1 / (μ (k + 1))` for `μ ∈ [1, 2)` satisfies
Assumption 2.10 with exact inverse-difference `1/α_{k+1} - 1/α_k = μ`. -/
theorem harmonicStepsize_stepsizeSeq {μ : ℝ} (hμ1 : 1 ≤ μ) (hμ2 : μ < 2) :
    StepsizeSeq (fun k : ℕ => 1 / (μ * ((k : ℝ) + 1))) := by
  have hμ0 : 0 < μ := lt_of_lt_of_le zero_lt_one hμ1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    have hk : 1 ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    constructor
    · positivity
    · rw [div_le_one (mul_pos hμ0 (by linarith))]
      nlinarith
  · have h1 : Tendsto (fun k : ℕ => (1 / μ) * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 / μ)
    refine h1.congr (fun k => one_div_mul_one_div μ ((k : ℝ) + 1))
  · refine ⟨μ, hμ2, Filter.Eventually.of_forall (fun k => ?_)⟩
    have hdiff : 1 / (1 / (μ * ((↑(k + 1) : ℝ) + 1))) - 1 / (1 / (μ * ((k : ℝ) + 1))) = μ := by
      rw [one_div_one_div, one_div_one_div]
      push_cast
      ring
    linarith
  · have hrew : (fun k : ℕ => (1 / (μ * ((k : ℝ) + 1))) / (1 / (μ * ((↑(k + 1) : ℝ) + 1)))) =
        (fun k : ℕ => 1 + 1 / ((k : ℝ) + 1)) := by
      ext k
      have hne1 : μ ≠ 0 := ne_of_gt hμ0
      have hne2 : (k : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp
    rw [hrew]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat

/-- Exact inverse-difference `limsup` for the harmonic family `α_k = 1 / (μ (k + 1))`. -/
lemma harmonicStepsize_inv_diff_limsup {μ : ℝ} :
    limsup (fun k : ℕ => 1 / (1 / (μ * ((↑(k + 1) : ℝ) + 1))) -
      1 / (1 / (μ * ((k : ℝ) + 1)))) atTop = μ := by
  have hconst : (fun k : ℕ => 1 / (1 / (μ * ((↑(k + 1) : ℝ) + 1))) -
      1 / (1 / (μ * ((k : ℝ) + 1)))) = fun _ => μ := by
    ext k
    rw [one_div_one_div, one_div_one_div]
    push_cast
    ring
  rw [hconst, Filter.limsup_const]

/-- **Corollary 3.6** (`cor:harmonic-complexity`):
For harmonic stepsizes `α_k = 1 / (k + 1)`, the Halpern iterates satisfy
`‖x_k - P_S(x₀)‖ = O((k + 1)^{-γ/(4-2γ)})`, and there exist `C > 0` and `k₀ : ℕ`
(independent of `ε`) such that for every `ε > 0`, taking `N ≥ max k₀ ⌈(C / ε)^{4γ⁻¹ - 2}⌉`
guarantees `‖x_N - P_S(x₀)‖ ≤ ε`. -/
theorem halpernSeq_harmonic_complexity {U : Fin m → Set E}
    (hU_cl : ∀ i, IsClosed (U i)) (hU_cvx : ∀ i, Convex ℝ (U i))
    (hS_ne : (interSet U).Nonempty)
    {T : ℕ → E → E} {x₀ : E} {c₀ γ c : ℝ}
    (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ 1)
    (hdec : ∀ k, ∀ s ∈ interSet U,
      ‖T k (halpernSeq T (fun j => 1 / ((j : ℝ) + 1)) x₀ k) - s‖ ^ 2 ≤
        ‖halpernSeq T (fun j => 1 / ((j : ℝ) + 1)) x₀ k - s‖ ^ 2 -
          c₀ * (maxViolation U (halpernSeq T (fun j => 1 / ((j : ℝ) + 1)) x₀ k)) ^ 2)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hc1 : 1 ≤ c)
    (heb : ∀ k, distToInter U (halpernSeq T (fun j => 1 / ((j : ℝ) + 1)) x₀ k) ≤
      c * (maxViolation U (halpernSeq T (fun j => 1 / ((j : ℝ) + 1)) x₀ k)) ^ γ) :
    let α := fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 1)
    ((fun k => ‖halpernSeq T α x₀ k - metricProj (interSet U) x₀‖) =O[atTop]
      (fun k => ((k : ℝ) + 1) ^ (-(γ / (4 - 2 * γ))))) ∧
    (∃ C > 0, ∃ k₀ : ℕ, ∀ ε > 0, ∀ N : ℕ, k₀ ≤ N →
      (C / ε) ^ (4 * γ⁻¹ - 2) ≤ (N : ℝ) + 1 →
      ‖halpernSeq T α x₀ N - metricProj (interSet U) x₀‖ ≤ ε) := by
  intro α
  have hα_eq : α = fun k : ℕ => 1 / ((1 : ℝ) * ((k : ℝ) + 1)) := by ext k; simp [α]
  have hα : StepsizeSeq α := by
    rw [hα_eq]; exact harmonicStepsize_stepsizeSeq le_rfl (by norm_num)
  have hbigO_α := halpernSeq_norm_isBigO hU_cl hU_cvx hS_ne hα hc₀_pos hc₀_le hdec
    hγ0 hγ1 hc1 heb
  have hpow_eq : ∀ k : ℕ, (α k) ^ (γ / (4 - 2 * γ)) =
      ((k : ℝ) + 1) ^ (-(γ / (4 - 2 * γ))) := by
    intro k
    simp only [α, one_div]
    rw [Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]
  have hbigO : (fun k => ‖halpernSeq T α x₀ k - metricProj (interSet U) x₀‖) =O[atTop]
      (fun k => ((k : ℝ) + 1) ^ (-(γ / (4 - 2 * γ)))) := by
    simpa only [hpow_eq] using hbigO_α
  refine ⟨hbigO, ?_⟩
  rw [Asymptotics.isBigO_iff] at hbigO
  obtain ⟨C₀, hC₀⟩ := hbigO
  rw [Filter.eventually_atTop] at hC₀
  obtain ⟨k₀, hk₀⟩ := hC₀
  set C := max C₀ 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨C, hC_pos, k₀, fun ε hε N hNk hN_bound => ?_⟩
  have hbound := hk₀ N hNk
  rw [Real.norm_of_nonneg (norm_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)] at hbound
  have hC_bound : ‖halpernSeq T α x₀ N - metricProj (interSet U) x₀‖ ≤
      C * ((N : ℝ) + 1) ^ (-(γ / (4 - 2 * γ))) :=
    le_trans hbound (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _))
  set q := γ / (4 - 2 * γ)
  have hq_pos : 0 < q := div_pos hγ0 (by linarith)
  have hq_inv : (4 * γ⁻¹ - 2) * q = 1 := by
    have hγne : γ ≠ 0 := ne_of_gt hγ0
    have h42 : 4 - 2 * γ ≠ 0 := by linarith
    have h1 : 4 * γ⁻¹ - 2 = (4 - 2 * γ) / γ := by field_simp
    rw [h1]
    simp only [q]
    field_simp [hγne, h42]
  have hpow_le : C / ε ≤ ((N : ℝ) + 1) ^ q := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (le_of_lt (div_pos hC_pos hε)) _)
      hN_bound (le_of_lt hq_pos)
    rw [← Real.rpow_mul (le_of_lt (div_pos hC_pos hε)), hq_inv, Real.rpow_one] at h1
    exact h1
  have hNpos : 0 < ((N : ℝ) + 1) ^ q := Real.rpow_pos_of_pos (by positivity) q
  have hCE : C ≤ ε * ((N : ℝ) + 1) ^ q := (div_le_iff₀ hε).mp hpow_le |>.trans_eq (by ring)
  have hmul : C * ((N : ℝ) + 1) ^ (-q) ≤ ε := by
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, div_le_iff₀ hNpos]
    exact hCE
  exact le_trans hC_bound hmul

/-- The `μ`-dependent factor `Φ(μ) = 1 / (μ^{p/2} √(2 - p μ))` in **Remark 3.7**,
where `p = γ / (2 - γ)`. -/
noncomputable def harmonicAsympFactor (γ μ : ℝ) : ℝ :=
  let p := γ / (2 - γ)
  1 / (μ ^ (p / 2) * Real.sqrt (2 - p * μ))

/-- **Remark 3.7** (`rem:best-harmonic`):
For `γ ∈ (0, 1]`, the optimal harmonic parameter `μ_* = 2 - γ` is admissible (`1 ≤ μ_* < 2`)
and minimizes `Φ(μ) = 1 / (μ^{p/2} √(2 - p μ))` over all `μ ∈ (0, 2/p)` (in particular over
all `μ ∈ [1, 2)`). -/
theorem harmonicAsympFactor_min {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    (1 ≤ 2 - γ ∧ 2 - γ < 2) ∧
    ∀ μ : ℝ, 0 < μ → μ < 2 / (γ / (2 - γ)) →
      harmonicAsympFactor γ (2 - γ) ≤ harmonicAsympFactor γ μ := by
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  intro μ hμ0 hμ_hi
  set p := γ / (2 - γ)
  have hp0 : 0 < p := div_pos hγ0 (by linarith)
  have hp1 : 0 < p + 1 := by linarith
  set μstar := 2 - γ
  have hμstar_eq : μstar = 2 / (p + 1) := by
    simp only [μstar, p]
    have h2γ : 2 - γ ≠ 0 := by linarith
    field_simp; ring
  have hμstar_pos : 0 < μstar := by linarith
  have h2pmu : 0 < 2 - p * μ := by
    have := (lt_div_iff₀ hp0).mp hμ_hi
    linarith
  have h2pmustar : 2 - p * μstar = μstar := by
    rw [hμstar_eq]
    have hp1ne : p + 1 ≠ 0 := ne_of_gt hp1
    field_simp; ring
  -- By weighted AM-GM with weights p/(p+1) and 1/(p+1):
  -- μ^{p/(p+1)} * (2 - p μ)^{1/(p+1)} ≤ (p/(p+1)) μ + (1/(p+1)) (2 - p μ) = 2/(p+1) = μstar.
  have hwa : 0 ≤ p / (p + 1) := div_nonneg (le_of_lt hp0) (le_of_lt hp1)
  have hwb : 0 ≤ 1 / (p + 1) := div_nonneg zero_le_one (le_of_lt hp1)
  have hwsum : p / (p + 1) + 1 / (p + 1) = 1 := by
    rw [← add_div, div_self (ne_of_gt hp1)]
  have hamgm := Real.geom_mean_le_arith_mean2_weighted hwa hwb
    (le_of_lt hμ0) (le_of_lt h2pmu) hwsum
  have harith : p / (p + 1) * μ + 1 / (p + 1) * (2 - p * μ) = μstar := by
    rw [hμstar_eq]
    have hp1ne : p + 1 ≠ 0 := ne_of_gt hp1
    field_simp; ring
  rw [harith] at hamgm
  -- Raise both sides to the power (p + 1) > 0:
  have hpow := Real.rpow_le_rpow
    (mul_nonneg (Real.rpow_nonneg (le_of_lt hμ0) _) (Real.rpow_nonneg (le_of_lt h2pmu) _))
    hamgm (le_of_lt hp1)
  rw [Real.mul_rpow (Real.rpow_nonneg (le_of_lt hμ0) _) (Real.rpow_nonneg (le_of_lt h2pmu) _),
    ← Real.rpow_mul (le_of_lt hμ0), ← Real.rpow_mul (le_of_lt h2pmu),
    div_mul_cancel₀ _ (ne_of_gt hp1), div_mul_cancel₀ _ (ne_of_gt hp1), Real.rpow_one] at hpow
  have hstar_pow : μstar ^ (p + 1) = μstar ^ p * (2 - p * μstar) := by
    rw [h2pmustar, Real.rpow_add hμstar_pos, Real.rpow_one]
  rw [hstar_pow] at hpow
  -- Take square roots and reciprocals:
  have hsqrt_le : Real.sqrt (μ ^ p * (2 - p * μ)) ≤ Real.sqrt (μstar ^ p * (2 - p * μstar)) :=
    Real.sqrt_le_sqrt hpow
  have hden_eq : ∀ t : ℝ, 0 < t → 0 < 2 - p * t →
      t ^ (p / 2) * Real.sqrt (2 - p * t) = Real.sqrt (t ^ p * (2 - p * t)) := by
    intro t ht0 ht2
    rw [Real.sqrt_mul (le_of_lt (Real.rpow_pos_of_pos ht0 p)), Real.sqrt_eq_rpow (t ^ p),
      ← Real.rpow_mul (le_of_lt ht0)]
    congr 2; ring
  have hden_pos : 0 < μ ^ (p / 2) * Real.sqrt (2 - p * μ) :=
    mul_pos (Real.rpow_pos_of_pos hμ0 _) (Real.sqrt_pos.mpr h2pmu)
  have hden_star_pos : 0 < μstar ^ (p / 2) * Real.sqrt (2 - p * μstar) :=
    mul_pos (Real.rpow_pos_of_pos hμstar_pos _) (Real.sqrt_pos.mpr (by rw [h2pmustar]; exact hμstar_pos))
  simp only [harmonicAsympFactor]
  rw [one_div_le_one_div hden_star_pos hden_pos,
    hden_eq μ hμ0 h2pmu, hden_eq μstar hμstar_pos (by rw [h2pmustar]; exact hμstar_pos)]
  exact hsqrt_le

end HolderRates

end Halpern
