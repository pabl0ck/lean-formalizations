import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Shared Convex Feasibility & Projection Infrastructure (`Common.Projections`)

This module provides the shared geometric foundations used across all three formalizations
(`Halpern`, `ecCRM`, and `PCRM`):

* `metricProj X z`: metric projection onto a subset `X` of a real inner product space, with
  existence, uniqueness, variational characterization, Pythagorean inequality, nonexpansiveness,
  and segment invariance (`metricProj_convex_comb_eq`, Bauschke–Combettes Prop. 3.21).
* `reflector X z = 2 • metricProj X z - z`.
* Convexity of `z ↦ Metric.infDist z X` and exact distances to supporting halfspaces and
  hyperplanes.
* Finite intersection `interSet U`, distance `distToInter U z`, maximal constraint violation
  `maxViolation U z`, two-set gap `maxGap X Y z`, and the continuity bridge
  `tendsto_distToInter_of_bounded_of_maxViolation`.
-/

open Set Metric Filter Topology
open scoped RealInnerProductSpace Classical

namespace Common

section MetricProj

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Metric projection `P_X(z)` of `z` onto a subset `X` of a real inner product space.
When `X` is nonempty, closed, and convex in a complete space `E`, `metricProj X z` is the
unique minimizer in `X` of `w ↦ ‖z - w‖`. -/
noncomputable def metricProj (X : Set E) (z : E) : E :=
  if h : ∃ v ∈ X, ‖z - v‖ = ⨅ w : X, ‖z - (w : E)‖ then Classical.choose h else z

/-- Reflector `R_X(z) = 2 P_X(z) - z`. -/
noncomputable def reflector (X : Set E) (z : E) : E :=
  (2 : ℝ) • metricProj X z - z

lemma reflector_sub (X : Set E) (z : E) :
    reflector X z - z = (2 : ℝ) • (metricProj X z - z) := by
  simp only [reflector, smul_sub, two_smul]; abel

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
  have hnorm : ‖v - p‖ ^ 2 ≤ 0 := by rwa [← real_inner_self_eq_norm_sq]
  have hzero : ‖v - p‖ = 0 := by nlinarith [norm_nonneg (v - p)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hzero)).symm

lemma metricProj_eq_self [CompleteSpace E] {X : Set E}
    (hX_cl : IsClosed X) (hX_cvx : Convex ℝ X) {z : E} (hz : z ∈ X) :
    metricProj X z = z :=
  eq_metricProj_of_inner_le_zero ⟨z, hz⟩ hX_cl hX_cvx hz
    (fun _ _ => by simp only [sub_self, inner_zero_left, le_refl])

/-- **Segment invariance of metric projection** (`[Bauschke2017, Prop. 3.21]`):
For any `y : E` and any `t ≥ 0` (in particular `t ∈ (0, 1)`), the point
`z = t • y + (1 - t) • P_X(y)` satisfies `P_X(z) = P_X(y)`. -/
lemma metricProj_convex_comb_eq [CompleteSpace E] {X : Set E}
    (hX_ne : X.Nonempty) (hX_cl : IsClosed X) (hX_cvx : Convex ℝ X)
    (y : E) {t : ℝ} (ht : 0 ≤ t) :
    metricProj X (t • y + (1 - t) • metricProj X y) = metricProj X y := by
  set p := metricProj X y
  have hp : p ∈ X := metricProj_mem hX_ne hX_cl hX_cvx y
  apply eq_metricProj_of_inner_le_zero hX_ne hX_cl hX_cvx hp
  intro w hw
  have hdiff : t • y + (1 - t) • p - p = t • (y - p) := by
    rw [sub_smul, one_smul, smul_sub]; abel
  rw [hdiff, inner_smul_left]
  simp only [conj_trivial]
  exact mul_nonpos_of_nonneg_of_nonpos ht (metricProj_inner_le_zero hX_ne hX_cl hX_cvx y w hw)

/-- Pythagorean inequality for projections onto nonempty closed convex sets:
`‖z - P_X(z)‖^2 + ‖P_X(z) - x‖^2 ≤ ‖z - x‖^2` for all `x ∈ X`. -/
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

lemma metricProj_norm_sub_le [CompleteSpace E] {X : Set E}
    (hX_ne : X.Nonempty) (hX_cl : IsClosed X) (hX_cvx : Convex ℝ X)
    (z : E) {x : E} (hx : x ∈ X) :
    ‖metricProj X z - x‖ ≤ ‖z - x‖ := by
  have h := metricProj_pythag hX_ne hX_cl hX_cvx z hx
  have hsq : ‖metricProj X z - x‖ ^ 2 ≤ ‖z - x‖ ^ 2 := by
    nlinarith [sq_nonneg ‖z - metricProj X z‖]
  nlinarith [norm_nonneg (metricProj X z - x), norm_nonneg (z - x)]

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
    simp only [smul_sub]; abel
  have h3 : ‖a • (x - px) + b • (y - py)‖ ≤ a * ‖x - px‖ + b * ‖y - py‖ := by
    calc ‖a • (x - px) + b • (y - py)‖
        ≤ ‖a • (x - px)‖ + ‖b • (y - py)‖ := norm_add_le _ _
      _ = |a| * ‖x - px‖ + |b| * ‖y - py‖ := by simp only [norm_smul, Real.norm_eq_abs]
      _ = a * ‖x - px‖ + b * ‖y - py‖ := by rw [abs_of_nonneg ha, abs_of_nonneg hb]
  rw [metricProj_norm_eq_infDist hX_ne hX_cl hX_cvx x,
    metricProj_norm_eq_infDist hX_ne hX_cl hX_cvx y] at h3
  rw [h2] at h1
  simpa only [smul_eq_mul] using le_trans h1 h3

lemma norm_sub_sq_ge_of_inner_le_zero {x p y : E} (h : ⟪x - p, y - p⟫ ≤ 0) :
    ‖x - p‖ ^ 2 + ‖p - y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  have heq : x - y = (x - p) - (y - p) := by abel
  have hsq : ‖x - y‖ ^ 2 = ‖x - p‖ ^ 2 - 2 * ⟪x - p, y - p⟫ + ‖y - p‖ ^ 2 := by
    rw [heq, norm_sub_sq_real]
  rw [norm_sub_rev p y]
  linarith

lemma isClosed_supportingHalfspace (x p : E) :
    IsClosed {y : E | ⟪x - p, y - p⟫ ≤ 0} := by
  have hcont : Continuous (fun y : E => ⟪x - p, y - p⟫) :=
    continuous_const.inner (continuous_id.sub continuous_const)
  exact isClosed_le hcont continuous_const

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

lemma isClosed_supportingHyperplane (x p : E) :
    IsClosed {y : E | ⟪x - p, y - p⟫ = 0} := by
  have hcont : Continuous (fun y : E => ⟪x - p, y - p⟫) :=
    continuous_const.inner (continuous_id.sub continuous_const)
  exact isClosed_eq hcont continuous_const

lemma convex_supportingHyperplane (x p : E) :
    Convex ℝ {y : E | ⟪x - p, y - p⟫ = 0} := by
  intro y₁ hy₁ y₂ hy₂ a b _ _ hab
  show ⟪x - p, a • y₁ + b • y₂ - p⟫ = 0
  have heq : a • y₁ + b • y₂ - p = a • (y₁ - p) + b • (y₂ - p) := by
    calc a • y₁ + b • y₂ - p
        = a • y₁ + b • y₂ - (a + b) • p := by rw [hab, one_smul]
      _ = a • (y₁ - p) + b • (y₂ - p) := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [heq, inner_add_right, inner_smul_right, inner_smul_right, hy₁, hy₂]
  ring

lemma metricProj_supportingHalfspace [CompleteSpace E] (x p : E) :
    metricProj {y : E | ⟪x - p, y - p⟫ ≤ 0} x = p := by
  apply eq_metricProj_of_inner_le_zero
    ⟨p, by simp⟩ (isClosed_supportingHalfspace x p) (convex_supportingHalfspace x p) (by simp)
  exact fun _ hw => hw

lemma metricProj_supportingHyperplane [CompleteSpace E] (x p : E) :
    metricProj {y : E | ⟪x - p, y - p⟫ = 0} x = p := by
  apply eq_metricProj_of_inner_le_zero
    ⟨p, by simp⟩ (isClosed_supportingHyperplane x p) (convex_supportingHyperplane x p) (by simp)
  exact fun _ hw => le_of_eq hw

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

section InterAndViolation

variable {E : Type*} [NormedAddCommGroup E]
variable {m : ℕ}

/-- The intersection `S = ⋂_{i=1}^m U_i`. -/
def interSet (U : Fin m → Set E) : Set E :=
  ⋂ i, U i

/-- Distance to the intersection `𝔇(z) = dist(z, S)`. -/
noncomputable def distToInter (U : Fin m → Set E) (z : E) : ℝ :=
  Metric.infDist z (interSet U)

/-- Maximal constraint violation `δ(z) = max_{1 ≤ i ≤ m} dist(z, U_i)`. -/
noncomputable def maxViolation (U : Fin m → Set E) (z : E) : ℝ :=
  if h : (Finset.univ : Finset (Fin m)).Nonempty then
    Finset.univ.sup' h (fun i => Metric.infDist z (U i))
  else 0

/-- Two-set feasibility gap `δ(z) = max {dist(z, X), dist(z, Y)}`. -/
noncomputable def maxGap (X Y : Set E) (z : E) : ℝ :=
  max (Metric.infDist z X) (Metric.infDist z Y)

lemma maxGap_nonneg (X Y : Set E) (z : E) : 0 ≤ maxGap X Y z :=
  le_trans Metric.infDist_nonneg (le_max_left _ _)

lemma continuous_maxGap (X Y : Set E) : Continuous (maxGap X Y) :=
  (Metric.continuous_infDist_pt X).max (Metric.continuous_infDist_pt Y)

lemma maxGap_eq_zero_iff {X Y : Set E} (hX_ne : X.Nonempty) (hY_ne : Y.Nonempty)
    (hX_cl : IsClosed X) (hY_cl : IsClosed Y) (z : E) :
    maxGap X Y z = 0 ↔ z ∈ X ∩ Y := by
  constructor
  · intro h0
    have hX : Metric.infDist z X = 0 :=
      le_antisymm (h0 ▸ le_max_left _ _) Metric.infDist_nonneg
    have hY : Metric.infDist z Y = 0 :=
      le_antisymm (h0 ▸ le_max_right _ _) Metric.infDist_nonneg
    exact ⟨(hX_cl.mem_iff_infDist_zero hX_ne).mpr hX, (hY_cl.mem_iff_infDist_zero hY_ne).mpr hY⟩
  · rintro ⟨hzX, hzY⟩
    simp [maxGap, Metric.infDist_zero_of_mem hzX, Metric.infDist_zero_of_mem hzY]

lemma maxViolation_nonneg (U : Fin m → Set E) (z : E) :
    0 ≤ maxViolation U z := by
  unfold maxViolation
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    exact le_trans Metric.infDist_nonneg (Finset.le_sup' (fun j => Metric.infDist z (U j)) hi)
  · exact le_rfl

lemma infDist_le_maxViolation (U : Fin m → Set E) (z : E) (i : Fin m) :
    Metric.infDist z (U i) ≤ maxViolation U z := by
  have h : (Finset.univ : Finset (Fin m)).Nonempty := ⟨i, Finset.mem_univ i⟩
  simp only [maxViolation, h, ↓reduceDIte]
  exact Finset.le_sup' (fun j => Metric.infDist z (U j)) (Finset.mem_univ i)

lemma maxViolation_le_iff [NeZero m] (U : Fin m → Set E) (z : E) (r : ℝ) :
    maxViolation U z ≤ r ↔ ∀ i : Fin m, Metric.infDist z (U i) ≤ r := by
  have h : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, NeZero.pos m⟩, Finset.mem_univ _⟩
  simp only [maxViolation, h, ↓reduceDIte, Finset.sup'_le_iff, Finset.mem_univ, forall_true_left]

lemma exists_eq_maxViolation [NeZero m] (U : Fin m → Set E) (z : E) :
    ∃ i : Fin m, Metric.infDist z (U i) = maxViolation U z := by
  have h : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, NeZero.pos m⟩, Finset.mem_univ _⟩
  simp only [maxViolation, h, ↓reduceDIte]
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' h (fun j => Metric.infDist z (U j))
  exact ⟨i, hi.symm⟩

lemma continuous_maxViolation (U : Fin m → Set E) :
    Continuous (maxViolation U) := by
  unfold maxViolation
  split_ifs with h
  · generalize (Finset.univ : Finset (Fin m)) = s at h ⊢
    induction h using Finset.Nonempty.cons_induction with
    | singleton i =>
      simpa using Metric.continuous_infDist_pt (U i)
    | cons i s hi hs ih =>
      have hfun : (fun z => (s.cons i hi).sup' (⟨i, Finset.mem_cons_self i s⟩)
          (fun j => Metric.infDist z (U j))) =
          (fun z => Metric.infDist z (U i) ⊔ s.sup' hs (fun j => Metric.infDist z (U j))) := by
        ext z; exact Finset.sup'_cons hs _
      rw [hfun]
      exact (Metric.continuous_infDist_pt (U i)).sup ih
  · exact continuous_const

lemma maxViolation_eq_zero_iff {U : Fin m → Set E}
    (hU_ne : ∀ i, (U i).Nonempty) (hU_cl : ∀ i, IsClosed (U i)) (z : E) :
    maxViolation U z = 0 ↔ z ∈ interSet U := by
  constructor
  · intro h0
    rw [interSet, Set.mem_iInter]
    intro i
    have hle : Metric.infDist z (U i) ≤ 0 := h0 ▸ infDist_le_maxViolation U z i
    have heq : Metric.infDist z (U i) = 0 := le_antisymm hle Metric.infDist_nonneg
    exact ((hU_cl i).mem_iff_infDist_zero (hU_ne i)).mpr heq
  · intro hz
    apply le_antisymm _ (maxViolation_nonneg U z)
    unfold maxViolation
    split_ifs with h
    · rw [Finset.sup'_le_iff]
      intro i _
      rw [Metric.infDist_zero_of_mem ((Set.mem_iInter.mp hz) i)]
    · exact le_rfl

end InterAndViolation

end Common
