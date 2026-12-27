import Halpern.Convergence
import Mathlib.Algebra.Order.Chebyshev

/-!
# Section 4.5: Successive Centralized Circumcentered Reflection Method (SCCRM)

This module defines:
* The geometric circumcenter `circumcenter x y z` of three points in a real inner product space,
  with its characterization `IsCircumcenter` and uniqueness (`IsCircumcenter.unique`).
* The reflector `reflector A x = 2 P_A x - x`, centralization operator `centralize A B`,
  two-set SCCRM operator `sccrmTwoOp A B`, and cyclic SCCRM operator `sccrmOp U`.
* Self-contained proofs from first principles of **Lemma 2.4** and **Lemma 2.5** of
  Behling–Bello-Cruz–Iusem–Santos (2024) (`sccrm_lemma24`, `sccrm_lemma25`).
* Verification of **Assumption 2.3** (`sccrmOp_localDecrease`) with constant
  `c₀ = 1 / (4 * (m - 1))` for `m ≥ 2`, together with the resulting Halpern convergence and
  explicit Hölder rate theorems.
-/

open Set Filter Metric Topology BigOperators Finset
open scoped RealInnerProductSpace Classical

namespace Halpern

/-! ### Circumcenters and Reflectors -/

section Circumcenter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `c` is the circumcenter of the three points `x, y, z` if `c ∈ aff{x, y, z}` and
`c` is equidistant from `x`, `y`, and `z`. -/
def IsCircumcenter (x y z c : E) : Prop :=
  (∃ α β : ℝ, c = x + α • (y - x) + β • (z - x)) ∧
  ‖c - x‖ = ‖c - y‖ ∧ ‖c - x‖ = ‖c - z‖

lemma IsCircumcenter.inner_eq_half_norm_sq {x y z c : E} (h : IsCircumcenter x y z c) :
    2 * ⟪c - x, y - x⟫ = ‖y - x‖ ^ 2 ∧ 2 * ⟪c - x, z - x⟫ = ‖z - x‖ ^ 2 := by
  obtain ⟨_, hxy, hxz⟩ := h
  constructor
  · have h1 : ‖c - y‖ ^ 2 = ‖c - x‖ ^ 2 - 2 * ⟪c - x, y - x⟫ + ‖y - x‖ ^ 2 := by
      have heq : c - y = (c - x) - (y - x) := by abel
      rw [heq, norm_sub_sq_real]
    have h2 : ‖c - x‖ ^ 2 = ‖c - y‖ ^ 2 := by rw [hxy]
    linarith
  · have h1 : ‖c - z‖ ^ 2 = ‖c - x‖ ^ 2 - 2 * ⟪c - x, z - x⟫ + ‖z - x‖ ^ 2 := by
      have heq : c - z = (c - x) - (z - x) := by abel
      rw [heq, norm_sub_sq_real]
    have h2 : ‖c - x‖ ^ 2 = ‖c - z‖ ^ 2 := by rw [hxz]
    linarith

/-- The circumcenter of three points is unique whenever it exists. -/
lemma IsCircumcenter.unique {x y z c₁ c₂ : E}
    (h₁ : IsCircumcenter x y z c₁) (h₂ : IsCircumcenter x y z c₂) : c₁ = c₂ := by
  have hi₁ := h₁.inner_eq_half_norm_sq
  have hi₂ := h₂.inner_eq_half_norm_sq
  obtain ⟨⟨α₁, β₁, hc₁⟩, _, _⟩ := h₁
  obtain ⟨⟨α₂, β₂, hc₂⟩, _, _⟩ := h₂
  have horth_y : ⟪c₁ - c₂, y - x⟫ = 0 := by
    have heq : c₁ - c₂ = (c₁ - x) - (c₂ - x) := by abel
    rw [heq, inner_sub_left]
    linarith [hi₁.1, hi₂.1]
  have horth_z : ⟪c₁ - c₂, z - x⟫ = 0 := by
    have heq : c₁ - c₂ = (c₁ - x) - (c₂ - x) := by abel
    rw [heq, inner_sub_left]
    linarith [hi₁.2, hi₂.2]
  have hdiff : c₁ - c₂ = (α₁ - α₂) • (y - x) + (β₁ - β₂) • (z - x) := by
    rw [hc₁, hc₂, sub_smul, sub_smul]; abel
  have hnorm_sq : ‖c₁ - c₂‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rhs; rw [hdiff]
    rw [inner_add_right, inner_smul_right, inner_smul_right, horth_y, horth_z]
    ring
  have h0 : ‖c₁ - c₂‖ = 0 := by nlinarith [norm_nonneg (c₁ - c₂)]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

/-- The circumcenter `circ(x, y, z)` of three points in `E` (defaults to `x` if nonexistent). -/
noncomputable def circumcenter (x y z : E) : E :=
  if h : ∃ c : E, IsCircumcenter x y z c then Classical.choose h else x

lemma circumcenter_eq_of_isCircumcenter {x y z c : E} (hc : IsCircumcenter x y z c) :
    circumcenter x y z = c := by
  have hex : ∃ c', IsCircumcenter x y z c' := ⟨c, hc⟩
  simp only [circumcenter, hex, ↓reduceDIte]
  exact (Classical.choose_spec hex).unique hc

/-- Reflector `R_A(x) = 2 P_A(x) - x`. -/
noncomputable def reflector (A : Set E) (x : E) : E :=
  (2 : ℝ) • metricProj A x - x

lemma reflector_sub (A : Set E) (x : E) :
    reflector A x - x = (2 : ℝ) • (metricProj A x - x) := by
  simp only [reflector, smul_sub, two_smul]; abel

end Circumcenter

/-! ### Two-set SCCRM operator and Lemmas 2.4 & 2.5 of Behling et al. (2024) -/

section SCCRMTwoSet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Alternating projection composition `Z_{A,B} = P_A ∘ P_B`. -/
noncomputable def sccrmZ (A B : Set E) (x : E) : E :=
  metricProj A (metricProj B x)

/-- Midpoint projection operator `Z̃_{A,B}(x) = (1/2) (P_A x + P_B x)`. -/
noncomputable def sccrmZtilde (A B : Set E) (x : E) : E :=
  ((1 : ℝ) / 2) • (metricProj A x + metricProj B x)

/-- Centralization operator `Z̄_{A,B} = Z̃_{A,B} ∘ Z_{A,B}`. -/
noncomputable def sccrmZbar (A B : Set E) (x : E) : E :=
  sccrmZtilde A B (sccrmZ A B x)

/-- Two-set circumcentered reflection operator `C_{A,B}(x) = circ(x, R_A x, R_B x)`. -/
noncomputable def sccrmCirc (A B : Set E) (x : E) : E :=
  circumcenter x (reflector A x) (reflector B x)

/-- Two-set SCCRM operator `T_{A,B}(x) = C_{A,B}(Z̄_{A,B}(x))`. -/
noncomputable def sccrmTwoOp (A B : Set E) (x : E) : E :=
  sccrmCirc A B (sccrmZbar A B x)

/-- **Lemma 2.4 of [BehlingBelloCruzIusemSantos2024]**:
If `b ∈ A` and `c = Z̃_{A,B}(b)`, then for any `s ∈ A ∩ B`,
`2 ‖b - c‖^2 ≤ ‖b - s‖^2 - ‖c - s‖^2` (in fact `‖b - s‖^2 - ‖c - s‖^2 ≥ (1/2) ‖b - P_B b‖^2`). -/
lemma sccrm_lemma24 {A B : Set E}
    (hA_cl : IsClosed A) (hA_cvx : Convex ℝ A)
    (hB_cl : IsClosed B) (hB_cvx : Convex ℝ B)
    {b s : E} (hb : b ∈ A) (_hsA : s ∈ A) (hsB : s ∈ B) :
    let c := sccrmZtilde A B b
    2 * ‖b - c‖ ^ 2 ≤ ‖b - s‖ ^ 2 - ‖c - s‖ ^ 2 := by
  intro c
  have hB_ne : B.Nonempty := ⟨s, hsB⟩
  set pb := metricProj B b
  have hPa : metricProj A b = b := metricProj_eq_self hA_cl hA_cvx hb
  have hc_eq : c = ((1 : ℝ) / 2) • (b + pb) := by
    simp only [c, sccrmZtilde, hPa, pb]
  have hbc : b - c = ((1 : ℝ) / 2) • (b - pb) := by
    rw [hc_eq, smul_add, smul_sub]
    calc b - ((1 / 2 : ℝ) • b + (1 / 2 : ℝ) • pb)
        = ((1 / 2 : ℝ) + (1 / 2 : ℝ)) • b - (1 / 2 : ℝ) • b - (1 / 2 : ℝ) • pb := by
          rw [add_halves, one_smul]; abel
      _ = (1 / 2 : ℝ) • b - (1 / 2 : ℝ) • pb := by rw [add_smul]; abel
  have hbc_sq : 2 * ‖b - c‖ ^ 2 = (1 / 2 : ℝ) * ‖b - pb‖ ^ 2 := by
    rw [hbc, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]
    ring
  -- Parallelogram law on u = b - s and v = pb - s:
  -- ‖(u + v)/2‖^2 + ‖(u - v)/2‖^2 = (‖u‖^2 + ‖v‖^2)/2.
  set u := b - s
  set v := pb - s
  have hcs : c - s = ((1 : ℝ) / 2) • (u + v) := by
    rw [hc_eq]
    simp only [u, v, smul_add, smul_sub]
    calc (1 / 2 : ℝ) • b + (1 / 2 : ℝ) • pb - s
        = (1 / 2 : ℝ) • b + (1 / 2 : ℝ) • pb - ((1 / 2 : ℝ) + (1 / 2 : ℝ)) • s := by
          rw [add_halves, one_smul]
      _ = (1 / 2 : ℝ) • b - (1 / 2 : ℝ) • s + ((1 / 2 : ℝ) • pb - (1 / 2 : ℝ) • s) := by
          rw [add_smul]; abel
  have huv_sub : u - v = b - pb := by simp only [u, v]; abel
  have hpar : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
    rw [norm_add_sq_real u v, norm_sub_sq_real u v]; ring
  have hcs_sq : ‖c - s‖ ^ 2 = (1 / 4 : ℝ) * ‖u + v‖ ^ 2 := by
    rw [hcs, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]; ring
  have hpy : ‖b - pb‖ ^ 2 + ‖pb - s‖ ^ 2 ≤ ‖b - s‖ ^ 2 :=
    metricProj_pythag hB_ne hB_cl hB_cvx b hsB
  rw [hbc_sq, hcs_sq]
  -- From hpar: (1/4) ‖u + v‖^2 = (1/2) ‖u‖^2 + (1/2) ‖v‖^2 - (1/4) ‖u - v‖^2
  -- And hpy: ‖v‖^2 ≤ ‖u‖^2 - ‖b - pb‖^2
  -- So ‖u‖^2 - ‖c - s‖^2 ≥ (3/4) ‖b - pb‖^2 ≥ (1/2) ‖b - pb‖^2.
  have h1 : ‖u - v‖ ^ 2 = ‖b - pb‖ ^ 2 := by rw [huv_sub]
  have h2 : ‖b - s‖ ^ 2 = ‖u‖ ^ 2 := rfl
  have h3 : ‖pb - s‖ ^ 2 = ‖v‖ ^ 2 := rfl
  linarith [sq_nonneg ‖b - pb‖]

/-- **Lemma 2.5 of [BehlingBelloCruzIusemSantos2024]**:
If `b ∈ A` and `c = Z̃_{A,B}(b)` is the centralized point, then `y = C_{A,B}(c)` is a valid
circumcenter of `(c, R_A c, R_B c)` and satisfies `‖y - s‖^2 ≤ ‖c - s‖^2 - ‖c - y‖^2`
for every `s ∈ A ∩ B`. -/
lemma sccrm_lemma25 {A B : Set E}
    (hA_cl : IsClosed A) (hA_cvx : Convex ℝ A)
    (hB_cl : IsClosed B) (hB_cvx : Convex ℝ B)
    {b s : E} (hb : b ∈ A) (hsA : s ∈ A) (hsB : s ∈ B) :
    let c := sccrmZtilde A B b
    let y := sccrmCirc A B c
    ‖y - s‖ ^ 2 ≤ ‖c - s‖ ^ 2 - ‖c - y‖ ^ 2 := by
  intro c y
  have hA_ne : A.Nonempty := ⟨s, hsA⟩
  have hB_ne : B.Nonempty := ⟨s, hsB⟩
  set pb := metricProj B b
  have hpb_mem : pb ∈ B := metricProj_mem hB_ne hB_cl hB_cvx b
  have hPa_b : metricProj A b = b := metricProj_eq_self hA_cl hA_cvx hb
  have hc_eq : c = ((1 : ℝ) / 2) • (b + pb) := by
    simp only [c, sccrmZtilde, hPa_b, pb]
  -- Key property 1: P_B(c) = P_B(b) = pb!
  have hPb_c : metricProj B c = pb := by
    apply eq_metricProj_of_inner_le_zero hB_ne hB_cl hB_cvx hpb_mem
    intro w hw
    have hdiff : c - pb = ((1 : ℝ) / 2) • (b - pb) := by
      rw [hc_eq, smul_add, smul_sub]
      calc (1 / 2 : ℝ) • b + (1 / 2 : ℝ) • pb - pb
          = (1 / 2 : ℝ) • b + (1 / 2 : ℝ) • pb - ((1 / 2 : ℝ) + (1 / 2 : ℝ)) • pb := by
            rw [add_halves, one_smul]
        _ = (1 / 2 : ℝ) • b - (1 / 2 : ℝ) • pb := by rw [add_smul]; abel
    rw [hdiff, inner_smul_left]
    simp only [conj_trivial]
    have hle := metricProj_inner_le_zero hB_ne hB_cl hB_cvx b w hw
    linarith
  set u := metricProj A c - c
  set v := metricProj B c - c
  -- Key property 2: b - c = -v, so ⟪u, v⟫ + ‖u‖^2 ≤ 0 (obtuse angle!).
  have hbc_negv : b - c = -v := by
    have hv_eq : v = pb - c := by simp only [v, hPb_c]
    rw [hv_eq, hc_eq, smul_add]
    calc b - ((1 / 2 : ℝ) • b + (1 / 2 : ℝ) • pb)
        = ((1 / 2 : ℝ) + (1 / 2 : ℝ)) • b - ((1 / 2 : ℝ) • b + (1 / 2 : ℝ) • pb) := by
          rw [add_halves, one_smul]
      _ = -(((1 / 2 : ℝ) + (1 / 2 : ℝ)) • pb - ((1 / 2 : ℝ) • b + (1 / 2 : ℝ) • pb)) := by
          rw [add_smul, add_smul]; abel
      _ = -(pb - ((1 / 2 : ℝ) • b + (1 / 2 : ℝ) • pb)) := by rw [add_halves, one_smul]
  have hobtuse : ⟪u, v⟫ + ‖u‖ ^ 2 ≤ 0 := by
    have h1 := metricProj_inner_le_zero hA_ne hA_cl hA_cvx c b hb
    have h2 : c - metricProj A c = -u := by simp only [u]; abel
    have h3 : b - metricProj A c = -v - u := by
      calc b - metricProj A c = (b - c) - (metricProj A c - c) := by abel
        _ = -v - u := by rw [hbc_negv]
    rw [h2, h3, inner_neg_left, inner_sub_right, inner_neg_right, real_inner_self_eq_norm_sq] at h1
    linarith
  have hRA : reflector A c - c = (2 : ℝ) • u := reflector_sub A c
  have hRB : reflector B c - c = (2 : ℝ) • v := reflector_sub B c
  -- Case 1: u = 0 (so R_A c = c, circumcenter is P_B c)
  by_cases hu0 : u = 0
  · have hRA_eq : reflector A c = c := by
      have := hRA; rw [hu0, smul_zero] at this; exact sub_eq_zero.mp this
    have hisc : IsCircumcenter c (reflector A c) (reflector B c) (metricProj B c) := by
      refine ⟨⟨0, 1 / 2, ?_⟩, ?_, ?_⟩
      · rw [zero_smul, add_zero, hRB, smul_smul]; norm_num; simp [v]
      · rw [hRA_eq]
      · have heq : metricProj B c - reflector B c = -(metricProj B c - c) := by
          simp only [reflector, two_smul]; abel
        rw [heq, norm_neg]
    have hy_eq : y = metricProj B c := circumcenter_eq_of_isCircumcenter hisc
    rw [hy_eq]
    have hpy := metricProj_pythag hB_ne hB_cl hB_cvx c hsB
    linarith
  · -- Since u ≠ 0 and ⟪u, v⟫ + ‖u‖^2 ≤ 0, we also have v ≠ 0 and ⟪u, v⟫ < 0!
    have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0)
    have huv_neg : ⟪u, v⟫ < 0 := by linarith
    have hv0 : v ≠ 0 := by
      intro hv; rw [hv, inner_zero_right] at huv_neg; linarith
    have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv0)
    -- Key property 3: Gram determinant D = ‖u‖^2 ‖v‖^2 - ⟪u, v⟫^2 > 0!
    set D := ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2
    have hD_nonneg : 0 ≤ D := by
      have hcs : |⟪u, v⟫| ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
      have hsq : ⟪u, v⟫ ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
        rw [← sq_abs ⟪u, v⟫]
        exact sq_le_sq' (by linarith [abs_nonneg ⟪u, v⟫, mul_nonneg (norm_nonneg u) (norm_nonneg v)]) hcs
      simp only [D]; nlinarith
    have hD_pos : 0 < D := by
      by_contra hD0
      have hDeq : D = 0 := le_antisymm (not_lt.mp hD0) hD_nonneg
      -- Then ‖‖u‖^2 • v - ⟪u, v⟫ • u‖^2 = ‖u‖^2 * D = 0, so v = (⟪u, v⟫ / ‖u‖^2) • u!
      have hcol_sq : ‖(‖u‖ ^ 2) • v - ⟪u, v⟫ • u‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (sq_nonneg _),
          Real.norm_eq_abs, inner_smul_left, inner_smul_right]
        simp only [conj_trivial, mul_pow, sq_abs]
        have : ⟪v, u⟫ = ⟪u, v⟫ := real_inner_comm u v
        rw [this]
        have hcalc : (‖u‖ ^ 2) ^ 2 * ‖v‖ ^ 2 - 2 * (‖u‖ ^ 2 * (⟪u, v⟫ * ⟪u, v⟫)) +
            ⟪u, v⟫ ^ 2 * ‖u‖ ^ 2 = ‖u‖ ^ 2 * D := by simp only [D]; ring
        rw [hcalc, hDeq, mul_zero]
      have hcol : (‖u‖ ^ 2) • v = ⟪u, v⟫ • u := by
        have h0 : ‖(‖u‖ ^ 2) • v - ⟪u, v⟫ • u‖ = 0 := by nlinarith [norm_nonneg ((‖u‖ ^ 2) • v - ⟪u, v⟫ • u)]
        exact sub_eq_zero.mp (norm_eq_zero.mp h0)
      set t := ⟪u, v⟫ / ‖u‖ ^ 2
      have ht_neg : t < 0 := div_neg_of_neg_of_pos huv_neg hu_pos
      have hv_eq : v = t • u := by
        have h1 : (‖u‖ ^ 2)⁻¹ • ((‖u‖ ^ 2) • v) = (‖u‖ ^ 2)⁻¹ • (⟪u, v⟫ • u) :=
          congrArg ((‖u‖ ^ 2)⁻¹ • ·) hcol
        rw [smul_smul, smul_smul, inv_mul_cancel₀ (ne_of_gt hu_pos), one_smul] at h1
        simpa [t, div_eq_inv_mul] using h1
      -- Contradiction with s ∈ A ∩ B:
      have hu_s : ‖u‖ ^ 2 ≤ ⟪u, s - c⟫ := by
        have h1 := metricProj_inner_le_zero hA_ne hA_cl hA_cvx c s hsA
        have h2 : c - metricProj A c = -u := by simp only [u]; abel
        have h3 : s - metricProj A c = (s - c) - u := by simp only [u]; abel
        rw [h2, h3, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at h1
        linarith
      have hv_s : ‖v‖ ^ 2 ≤ ⟪v, s - c⟫ := by
        have h1 := metricProj_inner_le_zero hB_ne hB_cl hB_cvx c s hsB
        have h2 : c - metricProj B c = -v := by simp only [v]; abel
        have h3 : s - metricProj B c = (s - c) - v := by simp only [v]; abel
        rw [h2, h3, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at h1
        linarith
      rw [hv_eq, inner_smul_left] at hv_s
      simp only [conj_trivial] at hv_s
      have hneg_prod : t * ⟪u, s - c⟫ < 0 := mul_neg_of_neg_of_pos ht_neg (lt_of_lt_of_le hu_pos hu_s)
      linarith [sq_nonneg ‖t • u‖]
    -- Explicit circumcenter formula y' = c + α • u + β • v with α > 0, β > 0!
    set α := ‖v‖ ^ 2 * (‖u‖ ^ 2 - ⟪u, v⟫) / D
    set β := ‖u‖ ^ 2 * (‖v‖ ^ 2 - ⟪u, v⟫) / D
    have hα_pos : 0 < α := div_pos (mul_pos hv_pos (by linarith)) hD_pos
    have hβ_pos : 0 < β := div_pos (mul_pos hu_pos (by linarith)) hD_pos
    set y' := c + α • u + β • v
    have hy'_sub : y' - c = α • u + β • v := by simp only [y']; abel
    have hD_ne : D ≠ 0 := ne_of_gt hD_pos
    have hEq_u : ⟪y' - c, u⟫ = ‖u‖ ^ 2 := by
      rw [hy'_sub, inner_add_left, inner_smul_left, inner_smul_left,
        real_inner_self_eq_norm_sq, real_inner_comm u v]
      simp only [conj_trivial, α, β]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD_ne]
      simp only [D]; ring
    have hEq_v : ⟪y' - c, v⟫ = ‖v‖ ^ 2 := by
      rw [hy'_sub, inner_add_left, inner_smul_left, inner_smul_left,
        real_inner_self_eq_norm_sq]
      simp only [conj_trivial, α, β]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD_ne]
      simp only [D]; ring
    have hisc : IsCircumcenter c (reflector A c) (reflector B c) y' := by
      refine ⟨⟨α / 2, β / 2, ?_⟩, ?_, ?_⟩
      · rw [hRA, hRB, smul_smul, smul_smul]
        have h1 : α / 2 * 2 = α := by ring
        have h2 : β / 2 * 2 = β := by ring
        rw [h1, h2]
      · have hsq : ‖y' - reflector A c‖ ^ 2 = ‖y' - c‖ ^ 2 := by
          have heq : y' - reflector A c = (y' - c) - (2 : ℝ) • u := by
            rw [← hRA]; abel
          rw [heq, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg zero_le_two,
            mul_pow, hEq_u]
          ring
        nlinarith [norm_nonneg (y' - c), norm_nonneg (y' - reflector A c)]
      · have hsq : ‖y' - reflector B c‖ ^ 2 = ‖y' - c‖ ^ 2 := by
          have heq : y' - reflector B c = (y' - c) - (2 : ℝ) • v := by
            rw [← hRB]; abel
          rw [heq, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg zero_le_two,
            mul_pow, hEq_v]
          ring
        nlinarith [norm_nonneg (y' - c), norm_nonneg (y' - reflector B c)]
    have hy_eq : y = y' := circumcenter_eq_of_isCircumcenter hisc
    rw [hy_eq]
    -- Show ⟪c - y', s - y'⟫ ≤ 0, whence ‖c - y'‖^2 + ‖y' - s‖^2 ≤ ‖c - s‖^2!
    have hu_sy : 0 ≤ ⟪u, s - y'⟫ := by
      have hsplit : s - y' = (s - metricProj A c) + (u - (y' - c)) := by
        simp only [u]; abel
      rw [hsplit, inner_add_right, inner_sub_right u u (y' - c), real_inner_self_eq_norm_sq,
        real_inner_comm (y' - c) u, hEq_u, sub_self, add_zero]
      have h1 := metricProj_inner_le_zero hA_ne hA_cl hA_cvx c s hsA
      have h2 : c - metricProj A c = -u := by simp only [u]; abel
      rw [h2, inner_neg_left] at h1
      linarith
    have hv_sy : 0 ≤ ⟪v, s - y'⟫ := by
      have hsplit : s - y' = (s - metricProj B c) + (v - (y' - c)) := by
        simp only [v]; abel
      rw [hsplit, inner_add_right, inner_sub_right v v (y' - c), real_inner_self_eq_norm_sq,
        real_inner_comm (y' - c) v, hEq_v, sub_self, add_zero]
      have h1 := metricProj_inner_le_zero hB_ne hB_cl hB_cvx c s hsB
      have h2 : c - metricProj B c = -v := by simp only [v]; abel
      rw [h2, inner_neg_left] at h1
      linarith
    have hinner_le : ⟪c - y', s - y'⟫ ≤ 0 := by
      have hneg : c - y' = -(y' - c) := by abel
      rw [hneg, hy'_sub, inner_neg_left, inner_add_left, inner_smul_left, inner_smul_left]
      simp only [conj_trivial]
      nlinarith
    have hpy := norm_sub_sq_ge_of_inner_le_zero hinner_le
    rw [norm_sub_rev y' s] at hpy ⊢
    linarith

end SCCRMTwoSet

/-! ### Full SCCRM cycle and Verification of Assumption 2.3 (Section 4.5) -/

section SCCRM

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {m : ℕ}

/-- Full cycle of `m - 1` two-set SCCRM steps:
`y_0 = x`, `y_{j+1} = T_{U_{j+1}, U_j}(y_j)` for `j < m - 1`. -/
noncomputable def sccrmChain (U : Fin m → Set E) (x : E) : ℕ → E
  | 0 => x
  | j + 1 =>
    if h : j + 1 < m then
      sccrmTwoOp (U ⟨j + 1, h⟩) (U ⟨j, by omega⟩) (sccrmChain U x j)
    else sccrmChain U x j

/-- The cyclic SCCRM operator `T_SCCRM = T_{U_m, U_{m-1}} ∘ ⋯ ∘ T_{U_2, U_1}`. -/
noncomputable def sccrmOp (U : Fin m → Set E) (x : E) : E :=
  sccrmChain U x (m - 1)

omit [CompleteSpace E] in
@[simp]
lemma sccrmChain_zero (U : Fin m → Set E) (x : E) : sccrmChain U x 0 = x := rfl

omit [CompleteSpace E] in
lemma sccrmChain_succ_of_lt (U : Fin m → Set E) (x : E) {j : ℕ} (hj : j + 1 < m) :
    sccrmChain U x (j + 1) =
      sccrmTwoOp (U ⟨j + 1, hj⟩) (U ⟨j, by omega⟩) (sccrmChain U x j) := by
  simp [sccrmChain, hj]

/-- **Section 4.5 (Verification of Assumption 2.3 for SCCRM)**:
For `m ≥ 2` closed convex sets with nonempty intersection `S`, `T_SCCRM` satisfies
Assumption 2.3 (`LocalDecrease`) with constant `c₀ = 1 / (4 * (m - 1))`. -/
theorem sccrmOp_localDecrease {U : Fin m → Set E} (hm : 2 ≤ m)
    (hU_cl : ∀ i, IsClosed (U i)) (hU_cvx : ∀ i, Convex ℝ (U i))
    (hS_ne : (interSet U).Nonempty) :
    LocalDecrease U (sccrmOp U) (1 / (4 * ((m : ℝ) - 1))) := by
  have : NeZero m := ⟨by omega⟩
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    linarith
  have hc₀_pos : 0 < 1 / (4 * ((m : ℝ) - 1)) := by positivity
  have hU_ne : ∀ i, (U i).Nonempty := fun i =>
    let ⟨s, hs⟩ := hS_ne
    ⟨s, Set.mem_iInter.mp hs i⟩
  refine ⟨hc₀_pos, fun s hs x => ?_⟩
  let y := sccrmChain U x
  -- Intermediate points a_j, b_j, c_j for each j < m - 1:
  let a : ℕ → E := fun j =>
    if h : j < m then metricProj (U ⟨j, h⟩) (y j) else y j
  let b : ℕ → E := fun j =>
    if h : j + 1 < m then metricProj (U ⟨j + 1, h⟩) (a j) else a j
  let c : ℕ → E := fun j =>
    if h : j + 1 < m then sccrmZtilde (U ⟨j + 1, h⟩) (U ⟨j, by omega⟩) (b j) else b j
  -- Step 1: Per-step residual descent (eq. 4.5):
  -- ‖y_j - a_j‖^2 + ‖a_j - b_j‖^2 + ‖b_j - c_j‖^2 + ‖c_j - y_{j+1}‖^2 ≤ ‖y_j - s‖^2 - ‖y_{j+1} - s‖^2.
  have hstep : ∀ j ∈ Finset.range (m - 1),
      ‖y j - a j‖ ^ 2 + ‖a j - b j‖ ^ 2 + ‖b j - c j‖ ^ 2 + ‖c j - y (j + 1)‖ ^ 2 ≤
        ‖y j - s‖ ^ 2 - ‖y (j + 1) - s‖ ^ 2 := by
    intro j hj
    have hj_lt : j < m - 1 := Finset.mem_range.mp hj
    have hj1 : j + 1 < m := by omega
    have hj0 : j < m := by omega
    let i0 : Fin m := ⟨j, hj0⟩
    let i1 : Fin m := ⟨j + 1, hj1⟩
    have ha_eq : a j = metricProj (U i0) (y j) := by simp [a, hj0, i0]
    have hb_eq : b j = metricProj (U i1) (a j) := by simp [b, hj1, i1]
    have hc_eq : c j = sccrmZtilde (U i1) (U i0) (b j) := by simp [c, hj1, i1, i0]
    have hy1_eq : y (j + 1) = sccrmCirc (U i1) (U i0) (c j) := by
      simp only [y, sccrmChain_succ_of_lt U x hj1, sccrmTwoOp, sccrmZbar, sccrmZ,
        hc_eq, hb_eq, ha_eq, i0, i1]
    have hb_mem : b j ∈ U i1 := by
      rw [hb_eq]; exact metricProj_mem (hU_ne i1) (hU_cl i1) (hU_cvx i1) _
    have hs0 : s ∈ U i0 := Set.mem_iInter.mp hs i0
    have hs1 : s ∈ U i1 := Set.mem_iInter.mp hs i1
    have hpy1 : ‖y j - a j‖ ^ 2 + ‖a j - s‖ ^ 2 ≤ ‖y j - s‖ ^ 2 := by
      rw [ha_eq]; exact metricProj_pythag (hU_ne i0) (hU_cl i0) (hU_cvx i0) (y j) hs0
    have hpy2 : ‖a j - b j‖ ^ 2 + ‖b j - s‖ ^ 2 ≤ ‖a j - s‖ ^ 2 := by
      rw [hb_eq]; exact metricProj_pythag (hU_ne i1) (hU_cl i1) (hU_cvx i1) (a j) hs1
    have h24 : 2 * ‖b j - c j‖ ^ 2 ≤ ‖b j - s‖ ^ 2 - ‖c j - s‖ ^ 2 := by
      rw [hc_eq]; exact sccrm_lemma24 (hU_cl i1) (hU_cvx i1) (hU_cl i0) (hU_cvx i0) hb_mem hs1 hs0
    have h25 : ‖y (j + 1) - s‖ ^ 2 ≤ ‖c j - s‖ ^ 2 - ‖c j - y (j + 1)‖ ^ 2 := by
      rw [hy1_eq, hc_eq]
      exact sccrm_lemma25 (hU_cl i1) (hU_cvx i1) (hU_cl i0) (hU_cvx i0) hb_mem hs1 hs0
    linarith [sq_nonneg ‖b j - c j‖]
  -- Step 2: Telescope the sum over j < m - 1.
  let seg : ℕ → ℝ := fun j => ‖y j - a j‖ + ‖a j - b j‖ + ‖b j - c j‖ + ‖c j - y (j + 1)‖
  let segSq : ℕ → ℝ := fun j => ‖y j - a j‖ ^ 2 + ‖a j - b j‖ ^ 2 + ‖b j - c j‖ ^ 2 + ‖c j - y (j + 1)‖ ^ 2
  have htele : ∑ j ∈ Finset.range (m - 1), segSq j ≤ ‖x - s‖ ^ 2 - ‖sccrmOp U x - s‖ ^ 2 := by
    calc ∑ j ∈ Finset.range (m - 1), segSq j
        ≤ ∑ j ∈ Finset.range (m - 1), (‖y j - s‖ ^ 2 - ‖y (j + 1) - s‖ ^ 2) :=
          Finset.sum_le_sum hstep
      _ = ‖y 0 - s‖ ^ 2 - ‖y (m - 1) - s‖ ^ 2 :=
          Finset.sum_range_sub' (fun j => ‖y j - s‖ ^ 2) (m - 1)
      _ = ‖x - s‖ ^ 2 - ‖sccrmOp U x - s‖ ^ 2 := rfl
  -- Step 3: Triangle inequality along the polygonal path visits every U_i.
  have hseg_nonneg : ∀ j, 0 ≤ seg j := fun j => by
    simp only [seg]; positivity
  have hpath_y : ∀ k ≤ m - 1, ‖x - y k‖ ≤ ∑ j ∈ Finset.range k, seg j := by
    intro k hk
    induction k with
    | zero => simp [y]
    | succ k ih =>
      have hk' : k ≤ m - 1 := by omega
      have hstep_tri : ‖y k - y (k + 1)‖ ≤ seg k := by
        have hsplit : y k - y (k + 1) =
            (y k - a k) + (a k - b k) + (b k - c k) + (c k - y (k + 1)) := by abel
        rw [hsplit]
        calc ‖(y k - a k) + (a k - b k) + (b k - c k) + (c k - y (k + 1))‖
            ≤ ‖(y k - a k) + (a k - b k) + (b k - c k)‖ + ‖c k - y (k + 1)‖ := norm_add_le _ _
          _ ≤ ‖(y k - a k) + (a k - b k)‖ + ‖b k - c k‖ + ‖c k - y (k + 1)‖ := by
              linarith [norm_add_le ((y k - a k) + (a k - b k)) (b k - c k)]
          _ ≤ ‖y k - a k‖ + ‖a k - b k‖ + ‖b k - c k‖ + ‖c k - y (k + 1)‖ := by
              linarith [norm_add_le (y k - a k) (a k - b k)]
      have htri : ‖x - y (k + 1)‖ ≤ ‖x - y k‖ + ‖y k - y (k + 1)‖ := by
        have hsplit : x - y (k + 1) = (x - y k) + (y k - y (k + 1)) := by abel
        rw [hsplit]; exact norm_add_le _ _
      rw [Finset.sum_range_succ]
      linarith [ih hk']
  have hdist_le_path : ∀ i : Fin m, Metric.infDist x (U i) ≤ ∑ j ∈ Finset.range (m - 1), seg j := by
    intro i
    cases hi : i.1 with
    | zero =>
      have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
      rw [hi0]
      have ha0_mem : a 0 ∈ U ⟨0, by omega⟩ := by
        simp only [a, show (0 : ℕ) < m by omega, ↓reduceDIte]
        exact metricProj_mem (hU_ne _) (hU_cl _) (hU_cvx _) _
      have h1 : Metric.infDist x (U ⟨0, by omega⟩) ≤ ‖x - a 0‖ := by
        rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem ha0_mem
      have h2 : ‖x - a 0‖ ≤ seg 0 := by
        simp only [seg, y, sccrmChain_zero]; linarith [norm_nonneg (a 0 - b 0),
          norm_nonneg (b 0 - c 0), norm_nonneg (c 0 - sccrmChain U x 1)]
      have h3 : seg 0 ≤ ∑ j ∈ Finset.range (m - 1), seg j :=
        Finset.single_le_sum (fun j _ => hseg_nonneg j) (Finset.mem_range.mpr (by omega))
      linarith
    | succ k =>
      have hk_lt : k < m - 1 := by have := i.2; omega
      have hik : i = ⟨k + 1, by omega⟩ := Fin.ext hi
      rw [hik]
      have hbk_mem : b k ∈ U ⟨k + 1, by omega⟩ := by
        simp only [b, show k + 1 < m by omega, ↓reduceDIte]
        exact metricProj_mem (hU_ne _) (hU_cl _) (hU_cvx _) _
      have h1 : Metric.infDist x (U ⟨k + 1, by omega⟩) ≤ ‖x - b k‖ := by
        rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hbk_mem
      have h2 : ‖x - b k‖ ≤ ‖x - y k‖ + ‖y k - a k‖ + ‖a k - b k‖ := by
        have hsplit : x - b k = (x - y k) + (y k - a k) + (a k - b k) := by abel
        rw [hsplit]
        calc ‖(x - y k) + (y k - a k) + (a k - b k)‖
            ≤ ‖(x - y k) + (y k - a k)‖ + ‖a k - b k‖ := norm_add_le _ _
          _ ≤ ‖x - y k‖ + ‖y k - a k‖ + ‖a k - b k‖ := by
              linarith [norm_add_le (x - y k) (y k - a k)]
      have h3 : ‖y k - a k‖ + ‖a k - b k‖ ≤ seg k := by
        simp only [seg]; linarith [norm_nonneg (b k - c k), norm_nonneg (c k - y (k + 1))]
      have h4 : ∑ j ∈ Finset.range (k + 1), seg j ≤ ∑ j ∈ Finset.range (m - 1), seg j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          (fun j _ _ => hseg_nonneg j)
      rw [Finset.sum_range_succ] at h4
      linarith [hpath_y k (by omega)]
  -- Step 4: Cauchy-Schwarz: (∑_{j < m-1} seg j)^2 ≤ 4 (m - 1) ∑_{j < m-1} segSq j.
  have hseg_sq : ∀ j, (seg j) ^ 2 ≤ 4 * segSq j := by
    intro j
    simp only [seg, segSq]
    nlinarith [sq_nonneg (‖y j - a j‖ - ‖a j - b j‖),
      sq_nonneg (‖y j - a j‖ - ‖b j - c j‖),
      sq_nonneg (‖y j - a j‖ - ‖c j - y (j + 1)‖),
      sq_nonneg (‖a j - b j‖ - ‖b j - c j‖),
      sq_nonneg (‖a j - b j‖ - ‖c j - y (j + 1)‖),
      sq_nonneg (‖b j - c j‖ - ‖c j - y (j + 1)‖)]
  have hcs : (∑ j ∈ Finset.range (m - 1), seg j) ^ 2 ≤
      4 * ((m : ℝ) - 1) * ∑ j ∈ Finset.range (m - 1), segSq j := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.range (m - 1)) (f := seg)
    rw [Finset.card_range, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at h1
    have h2 : ∑ j ∈ Finset.range (m - 1), (seg j) ^ 2 ≤
        4 * ∑ j ∈ Finset.range (m - 1), segSq j := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun j _ => hseg_sq j)
    have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt hm1_pos)
    linarith
  have hδ_le : maxViolation U x ≤ ∑ j ∈ Finset.range (m - 1), seg j :=
    (maxViolation_le_iff U x _).mpr hdist_le_path
  have hδ_sq : (maxViolation U x) ^ 2 ≤ 4 * ((m : ℝ) - 1) * (‖x - s‖ ^ 2 - ‖sccrmOp U x - s‖ ^ 2) := by
    have h1 : (maxViolation U x) ^ 2 ≤ (∑ j ∈ Finset.range (m - 1), seg j) ^ 2 :=
      sq_le_sq' (by linarith [maxViolation_nonneg U x,
        Finset.sum_nonneg (s := Finset.range (m - 1)) (fun j _ => hseg_nonneg j)]) hδ_le
    have h2 : 4 * ((m : ℝ) - 1) * ∑ j ∈ Finset.range (m - 1), segSq j ≤
        4 * ((m : ℝ) - 1) * (‖x - s‖ ^ 2 - ‖sccrmOp U x - s‖ ^ 2) :=
      mul_le_mul_of_nonneg_left htele (by linarith)
    exact le_trans (le_trans h1 hcs) h2
  have hdiv : (1 / (4 * ((m : ℝ) - 1))) * (maxViolation U x) ^ 2 ≤
      ‖x - s‖ ^ 2 - ‖sccrmOp U x - s‖ ^ 2 := by
    rw [one_div_mul_eq_div, div_le_iff₀ (by linarith : (0 : ℝ) < 4 * ((m : ℝ) - 1))]
    linarith
  linarith

/-- Global convergence of Halpern-SCCRM (Theorem 3.2 applied to Section 4.5). -/
theorem halpernSCCRM_tendsto_metricProj [FiniteDimensional ℝ E] {U : Fin m → Set E} (hm : 2 ≤ m)
    (hU_cl : ∀ i, IsClosed (U i)) (hU_cvx : ∀ i, Convex ℝ (U i))
    (hS_ne : (interSet U).Nonempty)
    {α : ℕ → ℝ} {x₀ : E}
    (hα_mem : ∀ k, 0 ≤ α k ∧ α k ≤ 1)
    (hα_zero : Tendsto α atTop (𝓝 0))
    (hα_sum : Tendsto (fun N => ∑ k ∈ Finset.range N, α k) atTop atTop) :
    Tendsto (halpernIter (sccrmOp U) α x₀) atTop (𝓝 (metricProj (interSet U) x₀)) :=
  halpernIter_tendsto_metricProj hU_cl hU_cvx hS_ne
    (sccrmOp_localDecrease hm hU_cl hU_cvx hS_ne) hα_mem hα_zero hα_sum

/-- Explicit norm-error rate of Halpern-SCCRM under `γ`-Hölder regularity
(Theorem 3.4 applied to Section 4.5). -/
theorem halpernSCCRM_norm_isBigO [FiniteDimensional ℝ E] {U : Fin m → Set E} (hm : 2 ≤ m)
    (hU_cl : ∀ i, IsClosed (U i)) (hU_cvx : ∀ i, Convex ℝ (U i))
    (hS_ne : (interSet U).Nonempty)
    {α : ℕ → ℝ} {x₀ : E} {γ : ℝ}
    (hα : StepsizeSeq α) (hreg : HolderRegular U γ) :
    (fun k => ‖halpernIter (sccrmOp U) α x₀ k - metricProj (interSet U) x₀‖) =O[atTop]
      (fun k => (α k) ^ (γ / (4 - 2 * γ))) := by
  have hc₀_le : 1 / (4 * ((m : ℝ) - 1)) ≤ 1 := by
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    rw [div_le_one (by linarith)]
    linarith
  exact halpernIter_norm_isBigO_of_holderRegular hU_cl hU_cvx hS_ne hα
    (sccrmOp_localDecrease hm hU_cl hU_cvx hS_ne) hc₀_le hreg

end SCCRM

end Halpern
