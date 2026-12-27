import Common.Circumcenter

/-!
# Extrapolated Centralized CRM: Centralization, Admissible Kernels, and Decrease Lemma (`ecCRM.Basic`)

This module formalizes Section 2 of Barros (*Deep Centralization for the Circumcentered
Reflection Method*, `ecCRM/manuscript.tex`):

* **Lemma 1** (`centralized_interp`): For `y ∈ Y`, `α ∈ (0, 1)`, and `z = α • y + (1 - α) • P_X y`:
  (i) `z` is centralized relative to `(X, Y)`;
  (ii) if `z` is not strictly centralized, then `z ∈ Y`;
  (iii) if `y ∈ P_Y(X) \ (X ∩ Y)`, then `z` is strictly centralized.
* **Definition 4** (`IsAdmissible`, `centralizerOp` `N_α`, `ecCRMOp` `𝒞_α`).
* **Definition 5** (`ecCRMSeq`): the ecCRM iteration `z_{k+1} = 𝒞_{α_k}(z_k)`.
* **Remark 1**: segment projection identity `P_X (N_α z) = P_X (T z)`, quasi-nonexpansivity of
  `N_α`, general admissibility criterion `P_Y ∘ J`, and concrete kernels `P_Y`,
  `P_Y ∘ P_X` (cCRM), and `P_Y ∘ P_X ∘ P_Y` (deep kernel).
* **Lemma 3** (`pcrmOp_decrease_maxGap`): for centralized `z` and `s ∈ X ∩ Y`,
  `‖PCRM(z) - s‖^2 ≤ ‖z - s‖^2 - max{δ(z), δ(PCRM(z))}^2`.
-/

open Set Metric Filter Topology
open scoped RealInnerProductSpace Classical

namespace ecCRM

open Common

section Centralization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **ecCRM Lemma 1** (`lem:centralized-interp`, centralization procedure):
Let `X, Y` be closed convex sets with `X` nonempty, `y ∈ Y`, `α ∈ (0, 1)`, and
`z = α • y + (1 - α) • P_X(y)`. Then:
(i) `z` is centralized relative to `(X, Y)`;
(ii) if `z` is not strictly centralized, then `z ∈ Y`;
(iii) if `y ∈ P_Y(X) \ (X ∩ Y)`, then `z` is strictly centralized. -/
theorem centralized_interp [CompleteSpace E] {X Y : Set E}
    (hX_ne : X.Nonempty) (hX_cl : IsClosed X) (hX_cvx : Convex ℝ X)
    (hY_cl : IsClosed Y) (hY_cvx : Convex ℝ Y)
    {y : E} (hyY : y ∈ Y) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let z := α • y + (1 - α) • metricProj X y
    IsCentralized X Y z ∧
    (¬ IsStrictlyCentralized X Y z → z ∈ Y) ∧
    (y ∈ metricProj Y '' X → y ∉ X ∩ Y → IsStrictlyCentralized X Y z) := by
  intro z
  have hY_ne : Y.Nonempty := ⟨y, hyY⟩
  set x := metricProj X y
  set pY := metricProj Y z
  have hPX_z : metricProj X z = x :=
    metricProj_convex_comb_eq hX_ne hX_cl hX_cvx y (le_of_lt hα0)
  have hzx : z - x = α • (y - x) := by
    simp only [z, sub_smul, one_smul, smul_sub]; abel
  have hyz : y - z = (1 - α) • (y - x) := by
    simp only [z, sub_smul, one_smul, smul_sub]; abel
  have h1mα_pos : 0 < 1 - α := sub_pos.mpr hα1
  have hratio_pos : 0 < α / (1 - α) := div_pos hα0 h1mα_pos
  have hzx_eq : z - x = (α / (1 - α)) • (y - z) := by
    rw [hzx, hyz, smul_smul, div_mul_cancel₀ α (ne_of_gt h1mα_pos)]
  have hvarY : ⟪z - pY, y - pY⟫ ≤ 0 :=
    metricProj_inner_le_zero hY_ne hY_cl hY_cvx z y hyY
  have hy_split : y - pY = (y - z) + (z - pY) := by abel
  rw [hy_split, inner_add_right, real_inner_self_eq_norm_sq, real_inner_comm (y - z) (z - pY)] at hvarY
  have hinner_le : ⟪z - metricProj X z, z - metricProj Y z⟫ ≤
      -(α / (1 - α)) * ‖z - pY‖ ^ 2 := by
    rw [hPX_z, hzx_eq, inner_smul_left]
    simp only [conj_trivial]
    change (α / (1 - α)) * ⟪y - z, z - pY⟫ ≤ -(α / (1 - α)) * ‖z - pY‖ ^ 2
    nlinarith
  have hcent : IsCentralized X Y z := by
    show ⟪z - metricProj X z, z - metricProj Y z⟫ ≤ 0
    nlinarith [sq_nonneg ‖z - pY‖]
  have hnot_strict : ¬ IsStrictlyCentralized X Y z → z ∈ Y := by
    intro hns
    have hge : 0 ≤ ⟪z - metricProj X z, z - metricProj Y z⟫ := not_lt.mp hns
    have hsq0 : ‖z - pY‖ ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right (by linarith) hratio_pos
    have hnorm0 : ‖z - pY‖ = 0 := by nlinarith [norm_nonneg (z - pY)]
    have hz_eq : z = pY := sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
    rw [hz_eq]
    exact metricProj_mem hY_ne hY_cl hY_cvx z
  refine ⟨hcent, hnot_strict, ?_⟩
  rintro ⟨x₀, hx₀X, hy_eq⟩ hy_not_inter
  by_contra hns
  have hzY : z ∈ Y := hnot_strict hns
  have hvar1 : ⟪x₀ - y, z - y⟫ ≤ 0 := by
    rw [← hy_eq]
    exact metricProj_inner_le_zero hY_ne hY_cl hY_cvx x₀ z hzY
  have hzy : z - y = (-(1 - α)) • (y - x) := by
    have h1 : z - y = -(y - z) := by abel
    rw [h1, hyz, neg_smul]
  rw [hzy, inner_smul_right] at hvar1
  have hinner_ge : 0 ≤ ⟪x₀ - y, y - x⟫ := by nlinarith
  have hvar2 : ⟪y - x, x₀ - x⟫ ≤ 0 :=
    metricProj_inner_le_zero hX_ne hX_cl hX_cvx y x₀ hx₀X
  have hx₀_split : x₀ - x = (x₀ - y) + (y - x) := by abel
  rw [hx₀_split, inner_add_right, real_inner_self_eq_norm_sq, real_inner_comm (x₀ - y) (y - x)] at hvar2
  have hyx0 : ‖y - x‖ = 0 := by nlinarith [norm_nonneg (y - x)]
  have hy_eq_x : y = x := sub_eq_zero.mp (norm_eq_zero.mp hyx0)
  have hyX : y ∈ X := hy_eq_x ▸ metricProj_mem hX_ne hX_cl hX_cvx y
  exact hy_not_inter ⟨hyX, hyY⟩

/-! ### Admissible Kernels, Centralizer `N_α`, ecCRM Operator `𝒞_α`, and Sequence -/

/-- **ecCRM Definition 4 (admissible operator)**: `T : E → E` is admissible relative to `(X, Y)`
if `Im(T) ⊆ Y` and `T` is quasi-nonexpansive with respect to `S = X ∩ Y`. -/
def IsAdmissible (X Y : Set E) (T : E → E) : Prop :=
  (∀ z : E, T z ∈ Y) ∧ (∀ s ∈ X ∩ Y, ∀ z : E, ‖T z - s‖ ≤ ‖z - s‖)

/-- Centralizer operator `N_α z = α • T z + (1 - α) • P_X (T z)`. -/
noncomputable def centralizerOp (X : Set E) (T : E → E) (α : ℝ) (z : E) : E :=
  α • T z + (1 - α) • metricProj X (T z)

/-- Extrapolated centralized CRM operator `𝒞_α z = PCRM_{X,Y}(N_α z)`. -/
noncomputable def ecCRMOp (X Y : Set E) (T : E → E) (α : ℝ) (z : E) : E :=
  pcrmOp X Y (centralizerOp X T α z)

/-- **ecCRM Definition 5**: the ecCRM iterate sequence `z_{k+1} = 𝒞_{α_k}(z_k)` starting at `z₀`. -/
noncomputable def ecCRMSeq (X Y : Set E) (T : E → E) (α : ℕ → ℝ) (z₀ : E) : ℕ → E
  | 0 => z₀
  | k + 1 => ecCRMOp X Y T (α k) (ecCRMSeq X Y T α z₀ k)

@[simp] lemma ecCRMSeq_zero (X Y : Set E) (T : E → E) (α : ℕ → ℝ) (z₀ : E) :
    ecCRMSeq X Y T α z₀ 0 = z₀ := rfl

@[simp] lemma ecCRMSeq_succ (X Y : Set E) (T : E → E) (α : ℕ → ℝ) (z₀ : E) (k : ℕ) :
    ecCRMSeq X Y T α z₀ (k + 1) = ecCRMOp X Y T (α k) (ecCRMSeq X Y T α z₀ k) := rfl

/-- **ecCRM Remark 1**: `P_X(N_α z) = P_X(T z)` for every `α ≥ 0`. -/
lemma metricProj_centralizerOp [CompleteSpace E] {X : Set E}
    (hX_ne : X.Nonempty) (hX_cl : IsClosed X) (hX_cvx : Convex ℝ X)
    (T : E → E) {α : ℝ} (hα : 0 ≤ α) (z : E) :
    metricProj X (centralizerOp X T α z) = metricProj X (T z) :=
  metricProj_convex_comb_eq hX_ne hX_cl hX_cvx (T z) hα

lemma centralizerOp_isCentralized [CompleteSpace E] {X Y : Set E}
    (hX_ne : X.Nonempty) (hX_cl : IsClosed X) (hX_cvx : Convex ℝ X)
    (hY_cl : IsClosed Y) (hY_cvx : Convex ℝ Y)
    {T : E → E} (hT : IsAdmissible X Y T) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (z : E) :
    IsCentralized X Y (centralizerOp X T α z) :=
  (centralized_interp hX_ne hX_cl hX_cvx hY_cl hY_cvx (hT.1 z) hα0 hα1).1

/-- Quasi-nonexpansivity of `N_α` relative to `S = X ∩ Y` (eq. `eq:sNa-sz-iter`). -/
lemma centralizerOp_norm_sub_le [CompleteSpace E] {X Y : Set E}
    (hX_cl : IsClosed X) (hX_cvx : Convex ℝ X)
    {T : E → E} (hT : IsAdmissible X Y T) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {s : E} (hs : s ∈ X ∩ Y) (z : E) :
    ‖centralizerOp X T α z - s‖ ≤ ‖T z - s‖ ∧ ‖centralizerOp X T α z - s‖ ≤ ‖z - s‖ := by
  have hsplit : centralizerOp X T α z - s =
      α • (T z - s) + (1 - α) • (metricProj X (T z) - s) := by
    simp only [centralizerOp, smul_sub, sub_smul, one_smul]; abel
  have h1 : ‖centralizerOp X T α z - s‖ ≤
      α * ‖T z - s‖ + (1 - α) * ‖metricProj X (T z) - s‖ := by
    rw [hsplit]
    calc ‖α • (T z - s) + (1 - α) • (metricProj X (T z) - s)‖
        ≤ ‖α • (T z - s)‖ + ‖(1 - α) • (metricProj X (T z) - s)‖ := norm_add_le _ _
      _ = α * ‖T z - s‖ + (1 - α) * ‖metricProj X (T z) - s‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hα0,
            Real.norm_of_nonneg (sub_nonneg.mpr hα1)]
  have h2 : ‖metricProj X (T z) - s‖ ≤ ‖T z - s‖ :=
    metricProj_norm_sub_le ⟨s, hs.1⟩ hX_cl hX_cvx (T z) hs.1
  have hleT : ‖centralizerOp X T α z - s‖ ≤ ‖T z - s‖ := by
    have hmul : (1 - α) * ‖metricProj X (T z) - s‖ ≤ (1 - α) * ‖T z - s‖ :=
      mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hα1)
    linarith
  exact ⟨hleT, le_trans hleT (hT.2 s hs z)⟩

lemma infDist_le_of_admissible [CompleteSpace E] {X Y : Set E}
    (hX_cl : IsClosed X) (hX_cvx : Convex ℝ X)
    (hY_cl : IsClosed Y) (hY_cvx : Convex ℝ Y)
    (hS_ne : (X ∩ Y).Nonempty) {T : E → E} (hT : IsAdmissible X Y T) (z : E) :
    Metric.infDist (T z) (X ∩ Y) ≤ Metric.infDist z (X ∩ Y) := by
  set p := metricProj (X ∩ Y) z
  have hp : p ∈ X ∩ Y := metricProj_mem hS_ne (hX_cl.inter hY_cl) (hX_cvx.inter hY_cvx) z
  calc Metric.infDist (T z) (X ∩ Y)
      ≤ ‖T z - p‖ := by rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hp
    _ ≤ ‖z - p‖ := hT.2 p hp z
    _ = Metric.infDist z (X ∩ Y) :=
        metricProj_norm_eq_infDist hS_ne (hX_cl.inter hY_cl) (hX_cvx.inter hY_cvx) z

lemma infDist_centralizerOp_le [CompleteSpace E] {X Y : Set E}
    (hX_cl : IsClosed X) (hX_cvx : Convex ℝ X)
    (hY_cl : IsClosed Y) (hY_cvx : Convex ℝ Y)
    (hS_ne : (X ∩ Y).Nonempty) {T : E → E} (hT : IsAdmissible X Y T)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (z : E) :
    Metric.infDist (centralizerOp X T α z) (X ∩ Y) ≤ Metric.infDist z (X ∩ Y) := by
  set p := metricProj (X ∩ Y) z
  have hp : p ∈ X ∩ Y := metricProj_mem hS_ne (hX_cl.inter hY_cl) (hX_cvx.inter hY_cvx) z
  calc Metric.infDist (centralizerOp X T α z) (X ∩ Y)
      ≤ ‖centralizerOp X T α z - p‖ := by rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hp
    _ ≤ ‖z - p‖ := (centralizerOp_norm_sub_le hX_cl hX_cvx hT hα0 hα1 hp z).2
    _ = Metric.infDist z (X ∩ Y) :=
        metricProj_norm_eq_infDist hS_ne (hX_cl.inter hY_cl) (hX_cvx.inter hY_cvx) z

/-- **Remark 1 (general admissible kernel construction)**: For any operator `J` that is
quasi-nonexpansive with respect to `X ∩ Y`, `P_Y ∘ J` is admissible. -/
lemma isAdmissible_comp_projY [CompleteSpace E] {X Y : Set E}
    (hY_ne : Y.Nonempty) (hY_cl : IsClosed Y) (hY_cvx : Convex ℝ Y)
    {J : E → E} (hJ : ∀ s ∈ X ∩ Y, ∀ z : E, ‖J z - s‖ ≤ ‖z - s‖) :
    IsAdmissible X Y (metricProj Y ∘ J) :=
  ⟨fun z => metricProj_mem hY_ne hY_cl hY_cvx (J z),
   fun s hs z => le_trans (metricProj_norm_sub_le hY_ne hY_cl hY_cvx (J z) hs.2) (hJ s hs z)⟩

/-- Remark 1 example 1: `T = P_Y` is admissible. -/
lemma isAdmissible_projY [CompleteSpace E] {X Y : Set E}
    (hY_ne : Y.Nonempty) (hY_cl : IsClosed Y) (hY_cvx : Convex ℝ Y) :
    IsAdmissible X Y (metricProj Y) :=
  isAdmissible_comp_projY hY_ne hY_cl hY_cvx (J := id) (fun _ _ _ => le_rfl)

/-- Remark 1 example 2 (cCRM kernel): `T = P_Y ∘ P_X` is admissible and `Im(T) ⊆ P_Y(X)`. -/
lemma isAdmissible_projY_projX [CompleteSpace E] {X Y : Set E}
    (hX_ne : X.Nonempty) (hX_cl : IsClosed X) (hX_cvx : Convex ℝ X)
    (hY_ne : Y.Nonempty) (hY_cl : IsClosed Y) (hY_cvx : Convex ℝ Y) :
    IsAdmissible X Y (metricProj Y ∘ metricProj X) ∧
    Set.range (metricProj Y ∘ metricProj X) ⊆ metricProj Y '' X := by
  refine ⟨isAdmissible_comp_projY hY_ne hY_cl hY_cvx
      (fun s hs z => metricProj_norm_sub_le hX_ne hX_cl hX_cvx z hs.1), ?_⟩
  rintro _ ⟨z, rfl⟩
  exact ⟨metricProj X z, metricProj_mem hX_ne hX_cl hX_cvx z, rfl⟩

/-- Remark 1 example 3 (deep kernel): `T_deep = P_Y ∘ P_X ∘ P_Y` is admissible and
`Im(T_deep) ⊆ P_Y(X)`. -/
lemma isAdmissible_deepKernel [CompleteSpace E] {X Y : Set E}
    (hX_ne : X.Nonempty) (hX_cl : IsClosed X) (hX_cvx : Convex ℝ X)
    (hY_ne : Y.Nonempty) (hY_cl : IsClosed Y) (hY_cvx : Convex ℝ Y) :
    IsAdmissible X Y (metricProj Y ∘ metricProj X ∘ metricProj Y) ∧
    Set.range (metricProj Y ∘ metricProj X ∘ metricProj Y) ⊆ metricProj Y '' X := by
  refine ⟨isAdmissible_comp_projY hY_ne hY_cl hY_cvx (fun s hs z =>
      le_trans (metricProj_norm_sub_le hX_ne hX_cl hX_cvx (metricProj Y z) hs.1)
        (metricProj_norm_sub_le hY_ne hY_cl hY_cvx z hs.2)), ?_⟩
  rintro _ ⟨z, rfl⟩
  exact ⟨metricProj X (metricProj Y z), metricProj_mem hX_ne hX_cl hX_cvx _, rfl⟩

/-- **ecCRM Lemma 3** (`lem:decreasedelta`):
For any centralized point `z` and any `s ∈ S = X ∩ Y`,
`‖PCRM(z) - s‖^2 ≤ ‖z - s‖^2 - (max {δ(z), δ(PCRM(z))})^2`. -/
theorem pcrmOp_decrease_maxGap [CompleteSpace E] {X Y : Set E}
    (hX_cl : IsClosed X) (hX_cvx : Convex ℝ X)
    (hY_cl : IsClosed Y) (hY_cvx : Convex ℝ Y)
    {z : E} (hcent : IsCentralized X Y z) {s : E} (hs : s ∈ X ∩ Y) :
    ‖pcrmOp X Y z - s‖ ^ 2 ≤
      ‖z - s‖ ^ 2 - (max (maxGap X Y z) (maxGap X Y (pcrmOp X Y z))) ^ 2 := by
  have hX_ne : X.Nonempty := ⟨s, hs.1⟩
  have hY_ne : Y.Nonempty := ⟨s, hs.2⟩
  set c := pcrmOp X Y z
  have hc_eq : c = metricProj (projHalfspace X z ∩ projHalfspace Y z) z :=
    (pcrmOp_eq_proj_halfspaces hX_cl hX_cvx hY_cl hY_cvx ⟨s, hs⟩ hcent).1
  have hSX_cl := isClosed_projHalfspace X z
  have hSX_cvx := convex_projHalfspace X z
  have hSY_cl := isClosed_projHalfspace Y z
  have hSY_cvx := convex_projHalfspace Y z
  have hs_H : s ∈ projHalfspace X z ∩ projHalfspace Y z :=
    ⟨subset_projHalfspace hX_ne hX_cl hX_cvx z hs.1,
     subset_projHalfspace hY_ne hY_cl hY_cvx z hs.2⟩
  have hc_H : c ∈ projHalfspace X z ∩ projHalfspace Y z := by
    rw [hc_eq]
    exact metricProj_mem ⟨s, hs_H⟩ (hSX_cl.inter hSY_cl) (hSX_cvx.inter hSY_cvx) z
  have hpyth_H : ‖z - c‖ ^ 2 + ‖c - s‖ ^ 2 ≤ ‖z - s‖ ^ 2 := by
    rw [hc_eq]
    exact metricProj_pythag ⟨s, hs_H⟩ (hSX_cl.inter hSY_cl) (hSX_cvx.inter hSY_cvx) z hs_H
  -- Bound both dist(z, C) and dist(c, C) by ‖z - c‖ for C ∈ {X, Y}:
  have hbound : ∀ {C : Set E}, C.Nonempty → IsClosed C → Convex ℝ C →
      c ∈ projHalfspace C z →
      Metric.infDist z C ≤ ‖z - c‖ ∧ Metric.infDist c C ≤ ‖z - c‖ := by
    intro C hC_ne hC_cl hC_cvx hcC
    have hinner : ⟪z - metricProj C z, c - metricProj C z⟫ ≤ 0 := by
      rw [projHalfspace_eq_supporting] at hcC
      exact hcC
    have hsq := norm_sub_sq_ge_of_inner_le_zero hinner
    have hdz : Metric.infDist z C = ‖z - metricProj C z‖ :=
      (metricProj_norm_eq_infDist hC_ne hC_cl hC_cvx z).symm
    have hdc : Metric.infDist c C ≤ ‖metricProj C z - c‖ := by
      rw [norm_sub_rev, ← dist_eq_norm]
      exact Metric.infDist_le_dist_of_mem (metricProj_mem hC_ne hC_cl hC_cvx z)
    have h1 : ‖z - metricProj C z‖ ≤ ‖z - c‖ := by
      nlinarith [sq_nonneg ‖metricProj C z - c‖, norm_nonneg (z - metricProj C z), norm_nonneg (z - c)]
    have h2 : ‖metricProj C z - c‖ ≤ ‖z - c‖ := by
      nlinarith [sq_nonneg ‖z - metricProj C z‖, norm_nonneg (metricProj C z - c), norm_nonneg (z - c)]
    exact ⟨hdz ▸ h1, le_trans hdc h2⟩
  obtain ⟨hdzX, hdcX⟩ := hbound hX_ne hX_cl hX_cvx hc_H.1
  obtain ⟨hdzY, hdcY⟩ := hbound hY_ne hY_cl hY_cvx hc_H.2
  have hmax_le : max (maxGap X Y z) (maxGap X Y c) ≤ ‖z - c‖ :=
    max_le (max_le hdzX hdzY) (max_le hdcX hdcY)
  have hmax_nn : 0 ≤ max (maxGap X Y z) (maxGap X Y c) :=
    le_trans (maxGap_nonneg X Y z) (le_max_left _ _)
  have hsq_max : (max (maxGap X Y z) (maxGap X Y c)) ^ 2 ≤ ‖z - c‖ ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (z - c)]) hmax_le
  linarith

end Centralization

end ecCRM
