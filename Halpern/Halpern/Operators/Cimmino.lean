import Halpern.Convergence
import Mathlib.Algebra.Order.Chebyshev

/-!
# Section 4.2: Cimmino's Method

This module defines Cimmino's operator `T_Cim x = (1 / m) ∑_{k=1}^m P_{U_k} x` and proves
that it satisfies **Assumption 2.3** (`LocalDecrease`) with constant `c₀ = 1 / m`, together
with the resulting Halpern convergence and explicit Hölder rate theorems.
-/

open Set Filter Metric Topology BigOperators Finset
open scoped RealInnerProductSpace

namespace Halpern

section Cimmino

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : ℕ}

/-- Cimmino's operator: arithmetic average of the metric projections onto `U_1, …, U_m`. -/
noncomputable def cimminoOp (U : Fin m → Set E) (x : E) : E :=
  ((1 : ℝ) / (m : ℝ)) • ∑ i : Fin m, metricProj (U i) x

/-- **Section 4.2 (Verification of Assumption 2.3 for Cimmino's method)**:
For `m ≥ 1` closed convex sets with nonempty intersection `S`, `T_Cim` satisfies
Assumption 2.3 (`LocalDecrease`) with constant `c₀ = 1 / m`. -/
theorem cimminoOp_localDecrease [CompleteSpace E] [NeZero m] {U : Fin m → Set E}
    (hU_cl : ∀ i, IsClosed (U i)) (hU_cvx : ∀ i, Convex ℝ (U i))
    (hS_ne : (interSet U).Nonempty) :
    LocalDecrease U (cimminoOp U) (1 / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  have hU_ne : ∀ i, (U i).Nonempty := fun i =>
    let ⟨s, hs⟩ := hS_ne
    ⟨s, Set.mem_iInter.mp hs i⟩
  refine ⟨div_pos zero_lt_one hm_pos, fun s hs x => ?_⟩
  let p : Fin m → E := fun i => metricProj (U i) x
  -- Step 1: Convexity of squared norm: ‖T_Cim x - s‖^2 ≤ (1/m) ∑_i ‖p_i - s‖^2.
  have havg_sub : cimminoOp U x - s = ((1 : ℝ) / (m : ℝ)) • ∑ i : Fin m, (p i - s) := by
    simp only [cimminoOp, p, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul]
    rw [one_div_mul_cancel hm_ne, one_smul]
  have hnorm_le : ‖cimminoOp U x - s‖ ^ 2 ≤ (1 / (m : ℝ)) * ∑ i : Fin m, ‖p i - s‖ ^ 2 := by
    rw [havg_sub, norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_one (le_of_lt hm_pos)),
      mul_pow]
    have htri : ‖∑ i : Fin m, (p i - s)‖ ≤ ∑ i : Fin m, ‖p i - s‖ := norm_sum_le _ _
    have hsq1 : ‖∑ i : Fin m, (p i - s)‖ ^ 2 ≤ (∑ i : Fin m, ‖p i - s‖) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (∑ i : Fin m, (p i - s)),
        Finset.sum_nonneg (s := Finset.univ) (fun i _ => norm_nonneg (p i - s))]) htri
    have hcs : (∑ i : Fin m, ‖p i - s‖) ^ 2 ≤ (m : ℝ) * ∑ i : Fin m, ‖p i - s‖ ^ 2 := by
      have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin m)))
        (f := fun i => ‖p i - s‖)
      simpa [Finset.card_univ, Fintype.card_fin] using h
    have hmul := mul_le_mul_of_nonneg_left (le_trans hsq1 hcs) (sq_nonneg (1 / (m : ℝ)))
    have hsimp : (1 / (m : ℝ)) ^ 2 * ((m : ℝ) * ∑ i : Fin m, ‖p i - s‖ ^ 2) =
        (1 / (m : ℝ)) * ∑ i : Fin m, ‖p i - s‖ ^ 2 := by field_simp
    linarith
  -- Step 2: Sum Proposition 2.2 over i : Fin m.
  have hsum_py : ∑ i : Fin m, (‖x - p i‖ ^ 2 + ‖p i - s‖ ^ 2) ≤ (m : ℝ) * ‖x - s‖ ^ 2 := by
    calc ∑ i : Fin m, (‖x - p i‖ ^ 2 + ‖p i - s‖ ^ 2)
        ≤ ∑ _i : Fin m, ‖x - s‖ ^ 2 :=
          Finset.sum_le_sum (fun i _ =>
            metricProj_pythag (hU_ne i) (hU_cl i) (hU_cvx i) x (Set.mem_iInter.mp hs i))
      _ = (m : ℝ) * ‖x - s‖ ^ 2 := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_add_distrib] at hsum_py
  have havg_py : (1 / (m : ℝ)) * ∑ i : Fin m, ‖x - p i‖ ^ 2 +
      (1 / (m : ℝ)) * ∑ i : Fin m, ‖p i - s‖ ^ 2 ≤ ‖x - s‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hsum_py (div_nonneg zero_le_one (le_of_lt hm_pos))
    have h2 : (1 / (m : ℝ)) * ((m : ℝ) * ‖x - s‖ ^ 2) = ‖x - s‖ ^ 2 := by field_simp
    linarith
  -- Step 3: Bound ∑ ‖x - p_i‖^2 below by δ(x)^2.
  obtain ⟨j, hj_eq⟩ := exists_eq_maxViolation U x
  have hδ_le_sum : (maxViolation U x) ^ 2 ≤ ∑ i : Fin m, ‖x - p i‖ ^ 2 := by
    rw [← hj_eq, ← metricProj_norm_eq_infDist (hU_ne j) (hU_cl j) (hU_cvx j) x]
    exact Finset.single_le_sum (f := fun i => ‖x - p i‖ ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ j)
  have hmul_δ : (1 / (m : ℝ)) * (maxViolation U x) ^ 2 ≤
      (1 / (m : ℝ)) * ∑ i : Fin m, ‖x - p i‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hδ_le_sum (div_nonneg zero_le_one (le_of_lt hm_pos))
  linarith

/-- Global convergence of Halpern-Cimmino (Theorem 3.2 applied to Section 4.2). -/
theorem halpernCimmino_tendsto_metricProj [FiniteDimensional ℝ E] [NeZero m] {U : Fin m → Set E}
    (hU_cl : ∀ i, IsClosed (U i)) (hU_cvx : ∀ i, Convex ℝ (U i))
    (hS_ne : (interSet U).Nonempty)
    {α : ℕ → ℝ} {x₀ : E}
    (hα_mem : ∀ k, 0 ≤ α k ∧ α k ≤ 1)
    (hα_zero : Tendsto α atTop (𝓝 0))
    (hα_sum : Tendsto (fun N => ∑ k ∈ Finset.range N, α k) atTop atTop) :
    Tendsto (halpernIter (cimminoOp U) α x₀) atTop (𝓝 (metricProj (interSet U) x₀)) :=
  halpernIter_tendsto_metricProj hU_cl hU_cvx hS_ne
    (cimminoOp_localDecrease hU_cl hU_cvx hS_ne) hα_mem hα_zero hα_sum

/-- Explicit norm-error rate of Halpern-Cimmino under `γ`-Hölder regularity
(Theorem 3.4 applied to Section 4.2). -/
theorem halpernCimmino_norm_isBigO [FiniteDimensional ℝ E] [NeZero m] {U : Fin m → Set E}
    (hU_cl : ∀ i, IsClosed (U i)) (hU_cvx : ∀ i, Convex ℝ (U i))
    (hS_ne : (interSet U).Nonempty)
    {α : ℕ → ℝ} {x₀ : E} {γ : ℝ}
    (hα : StepsizeSeq α) (hreg : HolderRegular U γ) :
    (fun k => ‖halpernIter (cimminoOp U) α x₀ k - metricProj (interSet U) x₀‖) =O[atTop]
      (fun k => (α k) ^ (γ / (4 - 2 * γ))) := by
  have hm1 : (1 : ℝ) / (m : ℝ) ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr (NeZero.pos m))]
    exact Nat.one_le_cast.mpr (NeZero.one_le)
  exact halpernIter_norm_isBigO_of_holderRegular hU_cl hU_cvx hS_ne hα
    (cimminoOp_localDecrease hU_cl hU_cvx hS_ne) hm1 hreg

end Cimmino

end Halpern
