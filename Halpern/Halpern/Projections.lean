import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Convex.Function

/-!
# Metric Projections onto Closed Convex Sets

This module defines the metric projection `metricProj X z` onto a subset `X` of a real
inner product space `E`, establishes its existence, uniqueness, and variational
characterization on nonempty closed convex sets, and proves:

* **Proposition 2.2** (`metricProj_pythag`): the Pythagorean inequality for projections
  onto closed convex sets, `‖z - P_X z‖^2 + ‖P_X z - x‖^2 ≤ ‖z - x‖^2` for all `x ∈ X`.
* Convexity of `z ↦ Metric.infDist z X` for nonempty convex sets `X`.
* Exact distance and projection formulas for supporting halfspaces and hyperplanes, used
  in Sections 4.3 (3PM), 4.4 (A3PM), and 4.6 (CRM).
-/

open Set Metric
open scoped RealInnerProductSpace Classical

namespace Halpern

section MetricProj

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Metric projection `P_X(z)` of `z` onto a subset `X` of a real inner product space.
When `X` is nonempty, closed, and convex in a complete space `E`, `metricProj X z` is the
unique minimizer in `X` of `w ↦ ‖z - w‖`. -/
noncomputable def metricProj (X : Set E) (z : E) : E :=
  if h : ∃ v ∈ X, ‖z - v‖ = ⨅ w : X, ‖z - (w : E)‖ then Classical.choose h else z

lemma exists_metricProj [CompleteSpace E] {X : Set E}
    (hX_ne : X.Nonempty) (hX_cl : IsClosed X) (hX_cvx : Convex ℝ X) (z : E) :
    ∃ v ∈ X, ‖z - v‖ = ⨅ w : X, ‖z - (w : E)‖ :=
  exists_norm_eq_iInf_of_complete_convex hX_ne hX_cl.isComplete hX_cvx z

lemma metricProj_mem [CompleteSpace E] {X : Set E}
    (hX_ne : X.Nonempty) (hX_cl : IsClosed X) (hX_cvx : Convex ℝ X) (z : E) :
    metricProj X z ∈ X := by
  have h := exists_metricProj hX_ne hX_cl hX_cvx z
  simp only [metricProj, h, ↓reduceDIte]
  exact (Classical.choose_spec h).1

lemma metricProj_norm_eq_iInf [CompleteSpace E] {X : Set E}
    (hX_ne : X.Nonempty) (hX_cl : IsClosed X) (hX_cvx : Convex ℝ X) (z : E) :
    ‖z - metricProj X z‖ = ⨅ w : X, ‖z - (w : E)‖ := by
  have h := exists_metricProj hX_ne hX_cl hX_cvx z
  simp only [metricProj, h, ↓reduceDIte]
  exact (Classical.choose_spec h).2

lemma metricProj_norm_eq_infDist [CompleteSpace E] {X : Set E}
    (hX_ne : X.Nonempty) (hX_cl : IsClosed X) (hX_cvx : Convex ℝ X) (z : E) :
    ‖z - metricProj X z‖ = Metric.infDist z X := by
  rw [metricProj_norm_eq_iInf hX_ne hX_cl hX_cvx z, Metric.infDist_eq_iInf]
  have : Nonempty X := hX_ne.to_subtype
  simp_rw [dist_eq_norm]

lemma metricProj_inner_le_zero [CompleteSpace E] {X : Set E}
    (hX_ne : X.Nonempty) (hX_cl : IsClosed X) (hX_cvx : Convex ℝ X) (z : E) :
    ∀ w ∈ X, ⟪z - metricProj X z, w - metricProj X z⟫ ≤ 0 :=
  (norm_eq_iInf_iff_real_inner_le_zero hX_cvx
    (metricProj_mem hX_ne hX_cl hX_cvx z)).1
    (metricProj_norm_eq_iInf hX_ne hX_cl hX_cvx z)

lemma eq_metricProj_of_inner_le_zero [CompleteSpace E] {X : Set E}
    (hX_ne : X.Nonempty) (hX_cl : IsClosed X) (hX_cvx : Convex ℝ X) {z v : E}
    (hv : v ∈ X) (hinner : ∀ w ∈ X, ⟪z - v, w - v⟫ ≤ 0) :
    metricProj X z = v := by
  set p := metricProj X z
  have hp : p ∈ X := metricProj_mem hX_ne hX_cl hX_cvx z
  have h1 : ⟪z - p, v - p⟫ ≤ 0 := metricProj_inner_le_zero hX_ne hX_cl hX_cvx z v hv
  have h2 : ⟪z - v, p - v⟫ ≤ 0 := hinner p hp
  have h3 : ⟪v - p, v - p⟫ ≤ 0 := by
    have heq : v - p = (z - p) - (z - v) := by abel
    have h4 : ⟪z - v, v - p⟫ = -⟪z - v, p - v⟫ := by
      rw [← inner_neg_right, neg_sub]
    calc ⟪v - p, v - p⟫
        = ⟪(z - p) - (z - v), v - p⟫ := by rw [heq]
      _ = ⟪z - p, v - p⟫ - ⟪z - v, v - p⟫ := inner_sub_left _ _ _
      _ = ⟪z - p, v - p⟫ + ⟪z - v, p - v⟫ := by rw [h4, sub_neg_eq_add]
      _ ≤ 0 := by linarith
  have hnorm : ‖v - p‖ ^ 2 ≤ 0 := by
    rwa [← real_inner_self_eq_norm_sq]
  have hzero : ‖v - p‖ = 0 := by nlinarith [norm_nonneg (v - p)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hzero)).symm

lemma metricProj_eq_self [CompleteSpace E] {X : Set E}
    (hX_cl : IsClosed X) (hX_cvx : Convex ℝ X) {z : E} (hz : z ∈ X) :
    metricProj X z = z :=
  eq_metricProj_of_inner_le_zero ⟨z, hz⟩ hX_cl hX_cvx hz (fun _ _ => by simp only [sub_self, inner_zero_left, le_refl])

/-- **Proposition 2.2** (Pythagorean inequality for projections):
For a nonempty closed convex set `X ⊆ E`, any `z ∈ E`, and any `x ∈ X`,
`‖z - P_X(z)‖^2 + ‖P_X(z) - x‖^2 ≤ ‖z - x‖^2`. -/
theorem metricProj_pythag [CompleteSpace E] {X : Set E}
    (hX_ne : X.Nonempty) (hX_cl : IsClosed X) (hX_cvx : Convex ℝ X)
    (z : E) {x : E} (hx : x ∈ X) :
    ‖z - metricProj X z‖ ^ 2 + ‖metricProj X z - x‖ ^ 2 ≤ ‖z - x‖ ^ 2 := by
  set p := metricProj X z
  have hinner : ⟪z - p, x - p⟫ ≤ 0 :=
    metricProj_inner_le_zero hX_ne hX_cl hX_cvx z x hx
  have heq : z - x = (z - p) - (x - p) := by abel
  have hsq : ‖z - x‖ ^ 2 = ‖z - p‖ ^ 2 - 2 * ⟪z - p, x - p⟫ + ‖x - p‖ ^ 2 := by
    rw [heq, norm_sub_sq_real]
  rw [norm_sub_rev p x]
  linarith

/-- Projection is quasi-nonexpansive with respect to points in `X`. -/
lemma metricProj_norm_sub_le [CompleteSpace E] {X : Set E}
    (hX_ne : X.Nonempty) (hX_cl : IsClosed X) (hX_cvx : Convex ℝ X)
    (z : E) {x : E} (hx : x ∈ X) :
    ‖metricProj X z - x‖ ≤ ‖z - x‖ := by
  have h := metricProj_pythag hX_ne hX_cl hX_cvx z hx
  have hsq : ‖metricProj X z - x‖ ^ 2 ≤ ‖z - x‖ ^ 2 := by
    nlinarith [sq_nonneg ‖z - metricProj X z‖]
  nlinarith [norm_nonneg (metricProj X z - x), norm_nonneg (z - x)]

/-- Metric projection is nonexpansive: `‖P_X u - P_X v‖ ≤ ‖u - v‖`. -/
lemma metricProj_nonexpansive [CompleteSpace E] {X : Set E}
    (hX_ne : X.Nonempty) (hX_cl : IsClosed X) (hX_cvx : Convex ℝ X) (u v : E) :
    ‖metricProj X u - metricProj X v‖ ≤ ‖u - v‖ := by
  set pu := metricProj X u
  set pv := metricProj X v
  have hpu : pu ∈ X := metricProj_mem hX_ne hX_cl hX_cvx u
  have hpv : pv ∈ X := metricProj_mem hX_ne hX_cl hX_cvx v
  have h1 : ⟪u - pu, pv - pu⟫ ≤ 0 := metricProj_inner_le_zero hX_ne hX_cl hX_cvx u pv hpv
  have h2 : ⟪v - pv, pu - pv⟫ ≤ 0 := metricProj_inner_le_zero hX_ne hX_cl hX_cvx v pu hpu
  have hle : ‖pu - pv‖ ^ 2 ≤ ⟪u - v, pu - pv⟫ := by
    have hsub : (u - v) - (pu - pv) = (u - pu) - (v - pv) := by abel
    have h3 : ⟪u - pu, pu - pv⟫ = -⟪u - pu, pv - pu⟫ := by
      rw [← inner_neg_right, neg_sub]
    have h4 : ⟪(u - v) - (pu - pv), pu - pv⟫ ≥ 0 := by
      rw [hsub, inner_sub_left, h3]
      linarith
    rw [inner_sub_left, real_inner_self_eq_norm_sq] at h4
    linarith
  have hcs : ⟪u - v, pu - pv⟫ ≤ ‖u - v‖ * ‖pu - pv‖ := real_inner_le_norm _ _
  have hsq : ‖pu - pv‖ ^ 2 ≤ ‖u - v‖ * ‖pu - pv‖ := le_trans hle hcs
  by_cases h0 : ‖pu - pv‖ = 0
  · rw [h0]; exact norm_nonneg _
  · have hpos : 0 < ‖pu - pv‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

/-- The distance function `z ↦ infDist z X` is convex when `X` is nonempty, closed, and convex. -/
lemma convexOn_infDist [CompleteSpace E] {X : Set E}
    (hX_ne : X.Nonempty) (hX_cl : IsClosed X) (hX_cvx : Convex ℝ X) :
    ConvexOn ℝ Set.univ (fun z : E => Metric.infDist z X) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  set px := metricProj X x
  set py := metricProj X y
  have hpx : px ∈ X := metricProj_mem hX_ne hX_cl hX_cvx x
  have hpy : py ∈ X := metricProj_mem hX_ne hX_cl hX_cvx y
  have hmem : a • px + b • py ∈ X := hX_cvx hpx hpy ha hb hab
  have h1 : Metric.infDist (a • x + b • y) X ≤ ‖(a • x + b • y) - (a • px + b • py)‖ := by
    rw [← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem hmem
  have h2 : (a • x + b • y) - (a • px + b • py) = a • (x - px) + b • (y - py) := by
    simp only [smul_sub]
    abel
  have h3 : ‖a • (x - px) + b • (y - py)‖ ≤ a * ‖x - px‖ + b * ‖y - py‖ := by
    calc ‖a • (x - px) + b • (y - py)‖
        ≤ ‖a • (x - px)‖ + ‖b • (y - py)‖ := norm_add_le _ _
      _ = |a| * ‖x - px‖ + |b| * ‖y - py‖ := by simp only [norm_smul, Real.norm_eq_abs]
      _ = a * ‖x - px‖ + b * ‖y - py‖ := by rw [abs_of_nonneg ha, abs_of_nonneg hb]
  rw [metricProj_norm_eq_infDist hX_ne hX_cl hX_cvx x,
    metricProj_norm_eq_infDist hX_ne hX_cl hX_cvx y] at h3
  rw [h2] at h1
  simpa only [smul_eq_mul] using le_trans h1 h3

/-- Pythagorean inequality for any point `p` satisfying the halfspace condition
`⟪x - p, y - p⟫ ≤ 0`. -/
lemma norm_sub_sq_ge_of_inner_le_zero {x p y : E} (h : ⟪x - p, y - p⟫ ≤ 0) :
    ‖x - p‖ ^ 2 + ‖p - y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  have heq : x - y = (x - p) - (y - p) := by abel
  have hsq : ‖x - y‖ ^ 2 = ‖x - p‖ ^ 2 - 2 * ⟪x - p, y - p⟫ + ‖y - p‖ ^ 2 := by
    rw [heq, norm_sub_sq_real]
  rw [norm_sub_rev p y]
  linarith

/-- Supporting halfspace `{y | ⟪x - p, y - p⟫ ≤ 0}` is closed. -/
lemma isClosed_supportingHalfspace (x p : E) :
    IsClosed {y : E | ⟪x - p, y - p⟫ ≤ 0} := by
  have hcont : Continuous (fun y : E => ⟪x - p, y - p⟫) := by fun_prop
  exact isClosed_le hcont continuous_const

/-- Supporting halfspace `{y | ⟪x - p, y - p⟫ ≤ 0}` is convex. -/
lemma convex_supportingHalfspace (x p : E) :
    Convex ℝ {y : E | ⟪x - p, y - p⟫ ≤ 0} := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  show ⟪x - p, a • y₁ + b • y₂ - p⟫ ≤ 0
  have heq : a • y₁ + b • y₂ - p = a • (y₁ - p) + b • (y₂ - p) := by
    calc a • y₁ + b • y₂ - p
        = a • y₁ + b • y₂ - (a + b) • p := by rw [hab, one_smul]
      _ = a • (y₁ - p) + b • (y₂ - p) := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [heq, inner_add_right, inner_smul_right, inner_smul_right]
  have h1 : a * ⟪x - p, y₁ - p⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha hy₁
  have h2 : b * ⟪x - p, y₂ - p⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb hy₂
  linarith

/-- Exact distance from `x` to the supporting halfspace `{y | ⟪x - p, y - p⟫ ≤ 0}` is `‖x - p‖`. -/
lemma infDist_supportingHalfspace (x p : E) :
    Metric.infDist x {y : E | ⟪x - p, y - p⟫ ≤ 0} = ‖x - p‖ := by
  set H : Set E := {y : E | ⟪x - p, y - p⟫ ≤ 0}
  have hp : p ∈ H := by simp [H]
  apply le_antisymm
  · rw [← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem hp
  · rw [Metric.infDist_eq_iInf]
    have : Nonempty H := ⟨⟨p, hp⟩⟩
    apply le_ciInf
    intro y
    rw [dist_eq_norm]
    have hsq := norm_sub_sq_ge_of_inner_le_zero y.2
    have hle : ‖x - p‖ ^ 2 ≤ ‖x - (y : E)‖ ^ 2 := by nlinarith [sq_nonneg ‖p - (y : E)‖]
    nlinarith [norm_nonneg (x - p), norm_nonneg (x - (y : E))]

/-- Exact distance from `x` to the hyperplane `{y | ⟪x - p, y - p⟫ = 0}` is `‖x - p‖`. -/
lemma infDist_supportingHyperplane (x p : E) :
    Metric.infDist x {y : E | ⟪x - p, y - p⟫ = 0} = ‖x - p‖ := by
  set H₀ : Set E := {y : E | ⟪x - p, y - p⟫ = 0}
  have hp : p ∈ H₀ := by simp [H₀]
  apply le_antisymm
  · rw [← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem hp
  · rw [Metric.infDist_eq_iInf]
    have : Nonempty H₀ := ⟨⟨p, hp⟩⟩
    apply le_ciInf
    intro y
    rw [dist_eq_norm]
    have hsq := norm_sub_sq_ge_of_inner_le_zero (le_of_eq y.2)
    have hle : ‖x - p‖ ^ 2 ≤ ‖x - (y : E)‖ ^ 2 := by nlinarith [sq_nonneg ‖p - (y : E)‖]
    nlinarith [norm_nonneg (x - p), norm_nonneg (x - (y : E))]

end MetricProj

end Halpern
