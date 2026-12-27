import Halpern.Convergence
import Mathlib.Algebra.Order.Chebyshev

/-!
# Section 4.1: Method of Alternating Projections (MAP)

This module defines the Method of Alternating Projections (cyclic projections) operator
`T_MAP x = P_{U_m} ⋯ P_{U_1} x` and proves that it satisfies **Assumption 2.3**
(`LocalDecrease`) with constant `c₀ = 1 / m`, together with the resulting Halpern
convergence and explicit Hölder rate theorems.
-/

open Set Filter Metric Topology BigOperators Finset
open scoped RealInnerProductSpace

namespace Halpern

section MAP

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : ℕ}

/-- Sequential projections `p_0 = x`, `p_{k+1} = P_{U_k}(p_k)` for `k < m`. -/
noncomputable def mapChain (U : Fin m → Set E) (x : E) : ℕ → E
  | 0 => x
  | k + 1 => if h : k < m then metricProj (U ⟨k, h⟩) (mapChain U x k) else mapChain U x k

/-- The Method of Alternating Projections operator `T_MAP x = P_{U_{m-1}} ⋯ P_{U_0} x`. -/
noncomputable def mapOp (U : Fin m → Set E) (x : E) : E :=
  mapChain U x m

omit [InnerProductSpace ℝ E] in
@[simp]
lemma mapChain_zero (U : Fin m → Set E) (x : E) : mapChain U x 0 = x := rfl

omit [InnerProductSpace ℝ E] in
lemma mapChain_succ_of_lt (U : Fin m → Set E) (x : E) {k : ℕ} (hk : k < m) :
    mapChain U x (k + 1) = metricProj (U ⟨k, hk⟩) (mapChain U x k) := by
  simp [mapChain, hk]

lemma mapChain_mem [CompleteSpace E] {U : Fin m → Set E}
    (hU_ne : ∀ i, (U i).Nonempty) (hU_cl : ∀ i, IsClosed (U i)) (hU_cvx : ∀ i, Convex ℝ (U i))
    (x : E) (i : Fin m) :
    mapChain U x (i.1 + 1) ∈ U i := by
  rw [mapChain_succ_of_lt U x i.2]
  exact metricProj_mem (hU_ne i) (hU_cl i) (hU_cvx i) _

/-- **Section 4.1 (Verification of Assumption 2.3 for MAP)**:
For `m ≥ 1` closed convex sets with nonempty intersection `S`, `T_MAP` satisfies
Assumption 2.3 (`LocalDecrease`) with constant `c₀ = 1 / m`. -/
theorem mapOp_localDecrease [CompleteSpace E] [NeZero m] {U : Fin m → Set E}
    (hU_cl : ∀ i, IsClosed (U i)) (hU_cvx : ∀ i, Convex ℝ (U i))
    (hS_ne : (interSet U).Nonempty) :
    LocalDecrease U (mapOp U) (1 / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hU_ne : ∀ i, (U i).Nonempty := fun i =>
    let ⟨s, hs⟩ := hS_ne
    ⟨s, Set.mem_iInter.mp hs i⟩
  refine ⟨div_pos zero_lt_one hm_pos, fun s hs x => ?_⟩
  let p := mapChain U x
  -- Step 1: By Proposition 2.2, ‖p_k - s‖^2 - ‖p_{k+1} - s‖^2 ≥ ‖p_k - p_{k+1}‖^2 for k < m.
  have hstep : ∀ k ∈ Finset.range m,
      ‖p k - p (k + 1)‖ ^ 2 ≤ ‖p k - s‖ ^ 2 - ‖p (k + 1) - s‖ ^ 2 := by
    intro k hk
    have hkm : k < m := Finset.mem_range.mp hk
    let i : Fin m := ⟨k, hkm⟩
    have hsi : s ∈ U i := Set.mem_iInter.mp hs i
    have hp1 : p (k + 1) = metricProj (U i) (p k) := mapChain_succ_of_lt U x hkm
    rw [hp1]
    have hpy := metricProj_pythag (hU_ne i) (hU_cl i) (hU_cvx i) (p k) hsi
    linarith
  -- Step 2: Telescope over k ∈ range m.
  have htele : ∑ k ∈ Finset.range m, ‖p k - p (k + 1)‖ ^ 2 ≤ ‖x - s‖ ^ 2 - ‖mapOp U x - s‖ ^ 2 := by
    calc ∑ k ∈ Finset.range m, ‖p k - p (k + 1)‖ ^ 2
        ≤ ∑ k ∈ Finset.range m, (‖p k - s‖ ^ 2 - ‖p (k + 1) - s‖ ^ 2) :=
          Finset.sum_le_sum hstep
      _ = ‖p 0 - s‖ ^ 2 - ‖p m - s‖ ^ 2 := by
          have h := Finset.sum_range_sub' (fun k => ‖p k - s‖ ^ 2) m
          exact h
      _ = ‖x - s‖ ^ 2 - ‖mapOp U x - s‖ ^ 2 := rfl
  -- Step 3: For each i : Fin m, dist(x, U_i)^2 ≤ m * ∑_{k < m} ‖p_k - p_{k+1}‖^2.
  obtain ⟨i, hi_eq⟩ := exists_eq_maxViolation U x
  set r := i.1 + 1
  have hr_le : r ≤ m := Nat.succ_le_of_lt i.2
  have hmem : p r ∈ U i := mapChain_mem hU_ne hU_cl hU_cvx x i
  have hdist_le : Metric.infDist x (U i) ≤ ‖x - p r‖ := by
    rw [← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem hmem
  have htri : ‖x - p r‖ ≤ ∑ k ∈ Finset.range r, ‖p k - p (k + 1)‖ := by
    have hsum_vec : ∑ k ∈ Finset.range r, (p k - p (k + 1)) = x - p r :=
      Finset.sum_range_sub' p r
    rw [← hsum_vec]
    exact norm_sum_le _ _
  have hcs : (∑ k ∈ Finset.range r, ‖p k - p (k + 1)‖) ^ 2 ≤
      (r : ℝ) * ∑ k ∈ Finset.range r, ‖p k - p (k + 1)‖ ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.range r) (f := fun k => ‖p k - p (k + 1)‖)
    simpa [Finset.card_range] using h
  have hsub_sum : ∑ k ∈ Finset.range r, ‖p k - p (k + 1)‖ ^ 2 ≤
      ∑ k ∈ Finset.range m, ‖p k - p (k + 1)‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hr_le) (fun _ _ _ => sq_nonneg _)
  have hδ_sq : (maxViolation U x) ^ 2 ≤ (m : ℝ) * ∑ k ∈ Finset.range m, ‖p k - p (k + 1)‖ ^ 2 := by
    rw [← hi_eq]
    have h1 : Metric.infDist x (U i) ≤ ∑ k ∈ Finset.range r, ‖p k - p (k + 1)‖ :=
      le_trans hdist_le htri
    have h2 : (Metric.infDist x (U i)) ^ 2 ≤ (∑ k ∈ Finset.range r, ‖p k - p (k + 1)‖) ^ 2 :=
      sq_le_sq' (by linarith [Metric.infDist_nonneg (x := x) (s := U i),
        Finset.sum_nonneg (s := Finset.range r) (fun k _ => norm_nonneg (p k - p (k + 1)))]) h1
    have hrm : (r : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hr_le
    have h3 : (r : ℝ) * ∑ k ∈ Finset.range r, ‖p k - p (k + 1)‖ ^ 2 ≤
        (m : ℝ) * ∑ k ∈ Finset.range m, ‖p k - p (k + 1)‖ ^ 2 :=
      mul_le_mul hrm hsub_sum (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (le_of_lt hm_pos)
    exact le_trans (le_trans h2 hcs) h3
  have hdiv : (1 / (m : ℝ)) * (maxViolation U x) ^ 2 ≤
      ∑ k ∈ Finset.range m, ‖p k - p (k + 1)‖ ^ 2 := by
    rw [one_div_mul_eq_div, div_le_iff₀ hm_pos]
    linarith
  linarith

/-- Global convergence of Halpern-MAP (Theorem 3.2 applied to Section 4.1). -/
theorem halpernMAP_tendsto_metricProj [FiniteDimensional ℝ E] [NeZero m] {U : Fin m → Set E}
    (hU_cl : ∀ i, IsClosed (U i)) (hU_cvx : ∀ i, Convex ℝ (U i))
    (hS_ne : (interSet U).Nonempty)
    {α : ℕ → ℝ} {x₀ : E}
    (hα_mem : ∀ k, 0 ≤ α k ∧ α k ≤ 1)
    (hα_zero : Tendsto α atTop (𝓝 0))
    (hα_sum : Tendsto (fun N => ∑ k ∈ Finset.range N, α k) atTop atTop) :
    Tendsto (halpernIter (mapOp U) α x₀) atTop (𝓝 (metricProj (interSet U) x₀)) :=
  halpernIter_tendsto_metricProj hU_cl hU_cvx hS_ne
    (mapOp_localDecrease hU_cl hU_cvx hS_ne) hα_mem hα_zero hα_sum

/-- Explicit norm-error rate of Halpern-MAP under `γ`-Hölder regularity
(Theorem 3.4 applied to Section 4.1). -/
theorem halpernMAP_norm_isBigO [FiniteDimensional ℝ E] [NeZero m] {U : Fin m → Set E}
    (hU_cl : ∀ i, IsClosed (U i)) (hU_cvx : ∀ i, Convex ℝ (U i))
    (hS_ne : (interSet U).Nonempty)
    {α : ℕ → ℝ} {x₀ : E} {γ : ℝ}
    (hα : StepsizeSeq α) (hreg : HolderRegular U γ) :
    (fun k => ‖halpernIter (mapOp U) α x₀ k - metricProj (interSet U) x₀‖) =O[atTop]
      (fun k => (α k) ^ (γ / (4 - 2 * γ))) := by
  have hm1 : (1 : ℝ) / (m : ℝ) ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr (NeZero.pos m))]
    exact Nat.one_le_cast.mpr (NeZero.one_le)
  exact halpernIter_norm_isBigO_of_holderRegular hU_cl hU_cvx hS_ne hα
    (mapOp_localDecrease hU_cl hU_cvx hS_ne) hm1 hreg

end MAP

end Halpern
