import Halpern.Convergence

/-!
# Section 4.3: Parallel Polyhedral Projection Method (3PM)

This module defines the supporting halfspaces `H_i(x)`, the polyhedral outer approximation
`Ω(x) = ⋂_i H_i(x)`, and the 3PM operator `T_3PM x = P_{Ω(x)}(x)`, and proves that `T_3PM`
satisfies **Assumption 2.3** (`LocalDecrease`) with optimal constant `c₀ = 1`.
-/

open Set Filter Metric Topology BigOperators Finset
open scoped RealInnerProductSpace

namespace Halpern

section ThreePM

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : ℕ}

/-- Supporting halfspace `H_i(x) = {y | ⟪x - P_{U_i}(x), y - P_{U_i}(x)⟫ ≤ 0}`. -/
noncomputable def supportingHalfspace (X : Set E) (x : E) : Set E :=
  {y : E | ⟪x - metricProj X x, y - metricProj X x⟫ ≤ 0}

/-- Polyhedral outer approximation `Ω(x) = ⋂_{i=1}^m H_i(x)`. -/
noncomputable def outerPolyhedron (U : Fin m → Set E) (x : E) : Set E :=
  ⋂ i : Fin m, supportingHalfspace (U i) x

/-- The 3PM operator `T_3PM(x) = P_{Ω(x)}(x)`. -/
noncomputable def threePMOp (U : Fin m → Set E) (x : E) : E :=
  metricProj (outerPolyhedron U x) x

lemma subset_supportingHalfspace [CompleteSpace E] {X : Set E}
    (hX_ne : X.Nonempty) (hX_cl : IsClosed X) (hX_cvx : Convex ℝ X) (x : E) :
    X ⊆ supportingHalfspace X x :=
  fun y hy => metricProj_inner_le_zero hX_ne hX_cl hX_cvx x y hy

lemma interSet_subset_outerPolyhedron [CompleteSpace E] {U : Fin m → Set E}
    (hU_ne : ∀ i, (U i).Nonempty) (hU_cl : ∀ i, IsClosed (U i)) (hU_cvx : ∀ i, Convex ℝ (U i))
    (x : E) :
    interSet U ⊆ outerPolyhedron U x := by
  intro s hs
  rw [outerPolyhedron, Set.mem_iInter]
  intro i
  exact subset_supportingHalfspace (hU_ne i) (hU_cl i) (hU_cvx i) x (Set.mem_iInter.mp hs i)

lemma outerPolyhedron_isClosed (U : Fin m → Set E) (x : E) :
    IsClosed (outerPolyhedron U x) :=
  isClosed_iInter (fun i => isClosed_supportingHalfspace x (metricProj (U i) x))

lemma outerPolyhedron_convex (U : Fin m → Set E) (x : E) :
    Convex ℝ (outerPolyhedron U x) :=
  convex_iInter (fun i => convex_supportingHalfspace x (metricProj (U i) x))

/-- **Section 4.3 (Verification of Assumption 2.3 for 3PM)**:
For `m ≥ 1` closed convex sets with nonempty intersection `S`, `T_3PM` satisfies
Assumption 2.3 (`LocalDecrease`) with constant `c₀ = 1`. -/
theorem threePMOp_localDecrease [CompleteSpace E] [NeZero m] {U : Fin m → Set E}
    (hU_cl : ∀ i, IsClosed (U i)) (hU_cvx : ∀ i, Convex ℝ (U i))
    (hS_ne : (interSet U).Nonempty) :
    LocalDecrease U (threePMOp U) 1 := by
  have hU_ne : ∀ i, (U i).Nonempty := fun i =>
    let ⟨s, hs⟩ := hS_ne
    ⟨s, Set.mem_iInter.mp hs i⟩
  refine ⟨zero_lt_one, fun s hs x => ?_⟩
  have hsub : interSet U ⊆ outerPolyhedron U x :=
    interSet_subset_outerPolyhedron hU_ne hU_cl hU_cvx x
  have hΩ_ne : (outerPolyhedron U x).Nonempty := hS_ne.mono hsub
  have hΩ_cl : IsClosed (outerPolyhedron U x) := outerPolyhedron_isClosed U x
  have hΩ_cvx : Convex ℝ (outerPolyhedron U x) := outerPolyhedron_convex U x
  -- Step 1: Pythagorean descent (eq. 4.3)
  have hpy : ‖x - threePMOp U x‖ ^ 2 + ‖threePMOp U x - s‖ ^ 2 ≤ ‖x - s‖ ^ 2 :=
    metricProj_pythag hΩ_ne hΩ_cl hΩ_cvx x (hsub hs)
  -- Step 2: ‖x - T_3PM x‖ ≥ δ(x)
  obtain ⟨i, hi_eq⟩ := exists_eq_maxViolation U x
  have hdist_ge : maxViolation U x ≤ ‖x - threePMOp U x‖ := by
    rw [← hi_eq, threePMOp, metricProj_norm_eq_infDist hΩ_ne hΩ_cl hΩ_cvx x]
    have hΩ_sub_Hi : outerPolyhedron U x ⊆ supportingHalfspace (U i) x := Set.iInter_subset _ i
    have hmono : Metric.infDist x (supportingHalfspace (U i) x) ≤
        Metric.infDist x (outerPolyhedron U x) :=
      Metric.infDist_le_infDist_of_subset hΩ_sub_Hi hΩ_ne
    have hHi_eq : Metric.infDist x (supportingHalfspace (U i) x) = Metric.infDist x (U i) := by
      rw [supportingHalfspace, infDist_supportingHalfspace,
        metricProj_norm_eq_infDist (hU_ne i) (hU_cl i) (hU_cvx i) x]
    linarith
  have hsq_ge : (maxViolation U x) ^ 2 ≤ ‖x - threePMOp U x‖ ^ 2 :=
    sq_le_sq' (by linarith [maxViolation_nonneg U x, norm_nonneg (x - threePMOp U x)]) hdist_ge
  linarith

/-- Global convergence of Halpern-3PM (Theorem 3.2 applied to Section 4.3). -/
theorem halpernThreePM_tendsto_metricProj [FiniteDimensional ℝ E] [NeZero m] {U : Fin m → Set E}
    (hU_cl : ∀ i, IsClosed (U i)) (hU_cvx : ∀ i, Convex ℝ (U i))
    (hS_ne : (interSet U).Nonempty)
    {α : ℕ → ℝ} {x₀ : E}
    (hα_mem : ∀ k, 0 ≤ α k ∧ α k ≤ 1)
    (hα_zero : Tendsto α atTop (𝓝 0))
    (hα_sum : Tendsto (fun N => ∑ k ∈ Finset.range N, α k) atTop atTop) :
    Tendsto (halpernIter (threePMOp U) α x₀) atTop (𝓝 (metricProj (interSet U) x₀)) :=
  halpernIter_tendsto_metricProj hU_cl hU_cvx hS_ne
    (threePMOp_localDecrease hU_cl hU_cvx hS_ne) hα_mem hα_zero hα_sum

/-- Explicit norm-error rate of Halpern-3PM under `γ`-Hölder regularity
(Theorem 3.4 applied to Section 4.3). -/
theorem halpernThreePM_norm_isBigO [FiniteDimensional ℝ E] [NeZero m] {U : Fin m → Set E}
    (hU_cl : ∀ i, IsClosed (U i)) (hU_cvx : ∀ i, Convex ℝ (U i))
    (hS_ne : (interSet U).Nonempty)
    {α : ℕ → ℝ} {x₀ : E} {γ : ℝ}
    (hα : StepsizeSeq α) (hreg : HolderRegular U γ) :
    (fun k => ‖halpernIter (threePMOp U) α x₀ k - metricProj (interSet U) x₀‖) =O[atTop]
      (fun k => (α k) ^ (γ / (4 - 2 * γ))) :=
  halpernIter_norm_isBigO_of_holderRegular hU_cl hU_cvx hS_ne hα
    (threePMOp_localDecrease hU_cl hU_cvx hS_ne) le_rfl hreg

end ThreePM

end Halpern
