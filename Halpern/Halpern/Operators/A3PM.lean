import Halpern.Convergence

/-!
# Section 4.4: Approximate Parallel Polyhedral Projection Method (A3PM)

This module defines the `ε`-approximate projection relation `IsApproxProj X ε x p`, proves
the approximate-projection lower bound `[Barros3pm, Lemma 3.2]` directly from the triangle
inequality, and verifies that the A3PM operator `T_A3PM` satisfies **Assumption 2.3**
(`LocalDecrease`) with constant `c₀ = (1 - ε)^4`.
-/

open Set Filter Metric Topology BigOperators Finset
open scoped RealInnerProductSpace

namespace Halpern

section A3PM

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : ℕ}

/-- Specification of an `ε`-approximate projection `p = P̂_X(x, ε)` onto a set `X`
(Section 4.4):
1. `dist(p, X) ≤ ε * dist(x, X)`, and
2. `X ⊆ {y | ⟪y - p, x - p⟫ ≤ 0}`. -/
structure IsApproxProj (X : Set E) (ε : ℝ) (x p : E) : Prop where
  infDist_le : Metric.infDist p X ≤ ε * Metric.infDist x X
  subset_halfspace : ∀ y ∈ X, ⟪y - p, x - p⟫ ≤ 0

/-- **[Barros3pm, Lemma 3.2]**: Every `ε`-approximate projection satisfies
`(1 - ε) * dist(x, X) ≤ ‖x - p‖`. -/
lemma IsApproxProj.norm_sub_ge {X : Set E} {ε : ℝ} {x p : E}
    (h : IsApproxProj X ε x p) :
    (1 - ε) * Metric.infDist x X ≤ ‖x - p‖ := by
  have htri : Metric.infDist x X ≤ Metric.infDist p X + dist x p :=
    Metric.infDist_le_infDist_add_dist
  rw [dist_eq_norm] at htri
  linarith [h.infDist_le]

/-- Approximate supporting halfspace `Ĥ_i(x) = {y | ⟪x - P̂_{U_i}(x), y - P̂_{U_i}(x)⟫ ≤ 0}`. -/
def approxHalfspace (p : E) (x : E) : Set E :=
  {y : E | ⟪x - p, y - p⟫ ≤ 0}

/-- Approximate polyhedral outer approximation `Ω̂(x) = ⋂_{i=1}^m Ĥ_i(x)`. -/
def approxOuterPolyhedron (pU : Fin m → E → E) (x : E) : Set E :=
  ⋂ i : Fin m, approxHalfspace (pU i x) x

/-- **Section 4.4 (Verification of Assumption 2.3 for A3PM)**:
Given accuracy `ε ∈ [0, 1)`, approximate projections `pU i x` onto each `U i`, and an
approximate projection `T x` of `x` onto `Ω̂(x) = ⋂_i Ĥ_i(x)`, the operator `T` satisfies
Assumption 2.3 (`LocalDecrease`) with constant `c₀ = (1 - ε)^4`. -/
theorem a3pm_localDecrease [NeZero m] {U : Fin m → Set E}
    (hS_ne : (interSet U).Nonempty)
    {ε : ℝ} (_hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {pU : Fin m → E → E} {T : E → E}
    (hpU : ∀ i x, IsApproxProj (U i) ε x (pU i x))
    (hT : ∀ x, IsApproxProj (approxOuterPolyhedron pU x) ε x (T x)) :
    LocalDecrease U T ((1 - ε) ^ 4) := by
  have h1mε_pos : 0 < 1 - ε := sub_pos.mpr hε1
  refine ⟨pow_pos h1mε_pos 4, fun s hs x => ?_⟩
  -- Step 1: S ⊆ Ω̂(x)
  have hsub : interSet U ⊆ approxOuterPolyhedron pU x := by
    intro y hy
    rw [approxOuterPolyhedron, Set.mem_iInter]
    intro i
    show ⟪x - pU i x, y - pU i x⟫ ≤ 0
    rw [real_inner_comm]
    exact (hpU i x).subset_halfspace y (Set.mem_iInter.mp hy i)
  have hΩ_ne : (approxOuterPolyhedron pU x).Nonempty := hS_ne.mono hsub
  -- Step 2: Pythagorean decrease (eq. 4.4)
  have hinner : ⟪x - T x, s - T x⟫ ≤ 0 := by
    rw [real_inner_comm]
    exact (hT x).subset_halfspace s (hsub hs)
  have hpy : ‖x - T x‖ ^ 2 + ‖T x - s‖ ^ 2 ≤ ‖x - s‖ ^ 2 :=
    norm_sub_sq_ge_of_inner_le_zero hinner
  -- Step 3: ‖x - T x‖ ≥ (1 - ε)^2 * δ(x)
  have h1 : (1 - ε) * Metric.infDist x (approxOuterPolyhedron pU x) ≤ ‖x - T x‖ :=
    (hT x).norm_sub_ge
  obtain ⟨i, hi_eq⟩ := exists_eq_maxViolation U x
  have h2 : Metric.infDist x (approxHalfspace (pU i x) x) ≤
      Metric.infDist x (approxOuterPolyhedron pU x) :=
    Metric.infDist_le_infDist_of_subset (Set.iInter_subset _ i) hΩ_ne
  have h3 : Metric.infDist x (approxHalfspace (pU i x) x) = ‖x - pU i x‖ :=
    infDist_supportingHalfspace x (pU i x)
  have h4 : (1 - ε) * Metric.infDist x (U i) ≤ ‖x - pU i x‖ :=
    (hpU i x).norm_sub_ge
  have hstep_ge : (1 - ε) ^ 2 * maxViolation U x ≤ ‖x - T x‖ := by
    rw [← hi_eq]
    have h23 : (1 - ε) * Metric.infDist x (U i) ≤ Metric.infDist x (approxOuterPolyhedron pU x) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left h23 (le_of_lt h1mε_pos)
    calc (1 - ε) ^ 2 * Metric.infDist x (U i)
        = (1 - ε) * ((1 - ε) * Metric.infDist x (U i)) := by ring
      _ ≤ (1 - ε) * Metric.infDist x (approxOuterPolyhedron pU x) := hmul
      _ ≤ ‖x - T x‖ := h1
  have hsq_ge : (1 - ε) ^ 4 * (maxViolation U x) ^ 2 ≤ ‖x - T x‖ ^ 2 := by
    have h := sq_le_sq'
      (by linarith [mul_nonneg (sq_nonneg (1 - ε)) (maxViolation_nonneg U x), norm_nonneg (x - T x)])
      hstep_ge
    have heq : ((1 - ε) ^ 2 * maxViolation U x) ^ 2 = (1 - ε) ^ 4 * (maxViolation U x) ^ 2 := by ring
    linarith
  linarith

/-- Global convergence of Halpern-A3PM (Theorem 3.2 applied to Section 4.4). -/
theorem halpernA3PM_tendsto_metricProj [FiniteDimensional ℝ E] [NeZero m] {U : Fin m → Set E}
    (hU_cl : ∀ i, IsClosed (U i)) (hU_cvx : ∀ i, Convex ℝ (U i))
    (hS_ne : (interSet U).Nonempty)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {pU : Fin m → E → E} {T : E → E}
    (hpU : ∀ i x, IsApproxProj (U i) ε x (pU i x))
    (hT : ∀ x, IsApproxProj (approxOuterPolyhedron pU x) ε x (T x))
    {α : ℕ → ℝ} {x₀ : E}
    (hα_mem : ∀ k, 0 ≤ α k ∧ α k ≤ 1)
    (hα_zero : Tendsto α atTop (𝓝 0))
    (hα_sum : Tendsto (fun N => ∑ k ∈ Finset.range N, α k) atTop atTop) :
    Tendsto (halpernIter T α x₀) atTop (𝓝 (metricProj (interSet U) x₀)) :=
  halpernIter_tendsto_metricProj hU_cl hU_cvx hS_ne
    (a3pm_localDecrease hS_ne hε0 hε1 hpU hT) hα_mem hα_zero hα_sum

/-- Explicit norm-error rate of Halpern-A3PM under `γ`-Hölder regularity
(Theorem 3.4 applied to Section 4.4). -/
theorem halpernA3PM_norm_isBigO [FiniteDimensional ℝ E] [NeZero m] {U : Fin m → Set E}
    (hU_cl : ∀ i, IsClosed (U i)) (hU_cvx : ∀ i, Convex ℝ (U i))
    (hS_ne : (interSet U).Nonempty)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {pU : Fin m → E → E} {T : E → E}
    (hpU : ∀ i x, IsApproxProj (U i) ε x (pU i x))
    (hT : ∀ x, IsApproxProj (approxOuterPolyhedron pU x) ε x (T x))
    {α : ℕ → ℝ} {x₀ : E} {γ : ℝ}
    (hα : StepsizeSeq α) (hreg : HolderRegular U γ) :
    (fun k => ‖halpernIter T α x₀ k - metricProj (interSet U) x₀‖) =O[atTop]
      (fun k => (α k) ^ (γ / (4 - 2 * γ))) := by
  have hc₀_le : (1 - ε) ^ 4 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  exact halpernIter_norm_isBigO_of_holderRegular hU_cl hU_cvx hS_ne hα
    (a3pm_localDecrease hS_ne hε0 hε1 hpU hT) hc₀_le hreg

end A3PM

end Halpern
