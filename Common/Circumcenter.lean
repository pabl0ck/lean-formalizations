import Common.Projections
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-!
# Circumcenters, Centralized Points, Parallel CRM Operator, and Slater Error Bound (`Common.Circumcenter`)

This module collects the shared circumcenter and centralization geometry used across
`Halpern` (`SCCRM`, `CRM`), `ecCRM`, and `PCRM`:

* **3-point circumcenter** `IsCircumcenter x y z c`, `circumcenter x y z`, and uniqueness.
* **General `(m + 1)`-point circumcenter** `IsCircumcenterFin pts c`, `circumcenterFin pts`,
  the four-point identity `four_point_norm_sq_identity` (PCRM eq. (5)), and uniqueness.
* **Centralized points** (`IsCentralized X Y z`, `IsStrictlyCentralized X Y z`) and the
  parallel circumcentered reflection operator `pcrmOp X Y z = circumcenter z (R_X z) (R_Y z)`.
* **Self-contained proof of `[BehlingBelloCruzIusemSantos2024, Lemma 2.3]`**
  (`pcrmOp_eq_proj_halfspaces`, `pcrmOp_eq_proj_hyperplanes` — ecCRM Lemma 2 & eq. (17)):
  for centralized `z`, `PCRM_{X,Y}(z) = P_{S_X^z ∩ S_Y^z}(z)`, and for strictly centralized `z`,
  also `PCRM_{X,Y}(z) = P_{H_X^z ∩ H_Y^z}(z)`.
* **Slater's interiority condition implies local Lipschitz error bound**
  (`slater_localErrorBound`): `(interior (X ∩ Y)).Nonempty` yields a local error bound
  `ω * dist(z, X ∩ Y) ≤ maxGap X Y z` on any ball around `z̄`.
-/

open Set Metric Filter Topology BigOperators Finset
open scoped RealInnerProductSpace Classical

namespace Common

section Circumcenter3

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `c` is the circumcenter of `{x, y, z}` if `c ∈ aff{x, y, z}` and `‖c - x‖ = ‖c - y‖ = ‖c - z‖`. -/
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

/-- Circumcenter `circ(x, y, z)` of three points in `E`. -/
noncomputable def circumcenter (x y z : E) : E :=
  if h : ∃ c : E, IsCircumcenter x y z c then Classical.choose h else x

lemma circumcenter_eq_of_isCircumcenter {x y z c : E} (hc : IsCircumcenter x y z c) :
    circumcenter x y z = c := by
  have hex : ∃ c', IsCircumcenter x y z c' := ⟨c, hc⟩
  simp only [circumcenter, hex, ↓reduceDIte]
  exact (Classical.choose_spec hex).unique hc

lemma circumcenter_self (z : E) : circumcenter z z z = z :=
  circumcenter_eq_of_isCircumcenter ⟨⟨0, 0, by simp⟩, rfl, rfl⟩

/-- Four-point parallelogram/inner-product identity (PCRM eq. (5)):
`‖a - b‖^2 - ‖b - c‖^2 + ‖c - d‖^2 - ‖d - a‖^2 = 2 ⟪a - c, d - b⟫`. -/
lemma four_point_norm_sq_identity (a b c d : E) :
    ‖a - b‖ ^ 2 - ‖b - c‖ ^ 2 + ‖c - d‖ ^ 2 - ‖d - a‖ ^ 2 = 2 * ⟪a - c, d - b⟫ := by
  rw [norm_sub_sq_real a b, norm_sub_sq_real b c, norm_sub_sq_real c d, norm_sub_sq_real d a,
    inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_comm d a, real_inner_comm c b, real_inner_comm d c]
  ring

/-- `c` is the circumcenter of finitely many points `pts : Fin (m + 1) → E` if
`c ∈ affineSpan ℝ (Set.range pts)` and `c` is equidistant from all `pts i`. -/
def IsCircumcenterFin {m : ℕ} (pts : Fin (m + 1) → E) (c : E) : Prop :=
  c ∈ affineSpan ℝ (Set.range pts) ∧ ∀ i : Fin (m + 1), ‖c - pts i‖ = ‖c - pts 0‖

/-- Uniqueness of the `(m + 1)`-point circumcenter (PCRM Lemma 8 (ii) mechanism). -/
lemma IsCircumcenterFin.unique {m : ℕ} {pts : Fin (m + 1) → E} {c₁ c₂ : E}
    (h₁ : IsCircumcenterFin pts c₁) (h₂ : IsCircumcenterFin pts c₂) : c₁ = c₂ := by
  have horth : ∀ i : Fin (m + 1), ⟪c₁ - c₂, pts i - pts 0⟫ = 0 := by
    intro i
    have hid := four_point_norm_sq_identity c₁ (pts 0) c₂ (pts i)
    have h1 : ‖c₁ - pts i‖ = ‖c₁ - pts 0‖ := h₁.2 i
    have h2 : ‖c₂ - pts i‖ = ‖c₂ - pts 0‖ := h₂.2 i
    rw [norm_sub_rev (pts 0) c₂, norm_sub_rev (pts i) c₁, h1, h2] at hid
    linarith
  have hmem_dir : c₁ - c₂ ∈ (affineSpan ℝ (Set.range pts)).direction := by
    simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction h₁.1 h₂.1
  -- The direction of affineSpan (range pts) is spanned by {pts i - pts 0}.
  have hdir_eq : (affineSpan ℝ (Set.range pts)).direction =
      Submodule.span ℝ (Set.range (fun i : Fin (m + 1) => pts i - pts 0)) := by
    rw [direction_affineSpan]
    apply le_antisymm
    · rw [vectorSpan_def, Submodule.span_le]
      rintro v ⟨p, ⟨i, rfl⟩, q, ⟨j, rfl⟩, rfl⟩
      have hdecomp : pts i -ᵥ pts j = (pts i - pts 0) - (pts j - pts 0) := by
        rw [vsub_eq_sub]; abel
      dsimp only
      rw [hdecomp]
      exact Submodule.sub_mem _
        (Submodule.subset_span ⟨i, rfl⟩) (Submodule.subset_span ⟨j, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact vsub_mem_vectorSpan ℝ (Set.mem_range_self i) (Set.mem_range_self 0)
  rw [hdir_eq] at hmem_dir
  have hinner0 : ⟪c₁ - c₂, c₁ - c₂⟫ = 0 := by
    refine Submodule.span_induction (p := fun v _ => ⟪c₁ - c₂, v⟫ = 0) ?_ (inner_zero_right _)
      (fun x y _ _ hx hy => by rw [inner_add_right, hx, hy, add_zero])
      (fun a x _ hx => by rw [inner_smul_right, hx, mul_zero]) hmem_dir
    rintro _ ⟨i, rfl⟩
    exact horth i
  rw [real_inner_self_eq_norm_sq] at hinner0
  have h0 : ‖c₁ - c₂‖ = 0 := by nlinarith [norm_nonneg (c₁ - c₂)]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

/-- General `(m + 1)`-point circumcenter `circumcenterFin pts`. -/
noncomputable def circumcenterFin {m : ℕ} (pts : Fin (m + 1) → E) : E :=
  if h : ∃ c : E, IsCircumcenterFin pts c then Classical.choose h else pts 0

lemma circumcenterFin_eq_of_isCircumcenterFin {m : ℕ} {pts : Fin (m + 1) → E} {c : E}
    (hc : IsCircumcenterFin pts c) : circumcenterFin pts = c := by
  have hex : ∃ c', IsCircumcenterFin pts c' := ⟨c, hc⟩
  simp only [circumcenterFin, hex, ↓reduceDIte]
  exact (Classical.choose_spec hex).unique hc

end Circumcenter3

/-! ### Centralized Points, Parallel CRM Operator, and Lemma 2.3 of Behling et al. (2024) -/

section CentralizedPCRM

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `z` is centralized relative to `(X, Y)` if `⟪z - P_X z, z - P_Y z⟫ ≤ 0`. -/
def IsCentralized (X Y : Set E) (z : E) : Prop :=
  ⟪z - metricProj X z, z - metricProj Y z⟫ ≤ 0

/-- `z` is strictly centralized relative to `(X, Y)` if `⟪z - P_X z, z - P_Y z⟫ < 0`. -/
def IsStrictlyCentralized (X Y : Set E) (z : E) : Prop :=
  ⟪z - metricProj X z, z - metricProj Y z⟫ < 0

lemma IsStrictlyCentralized.isCentralized {X Y : Set E} {z : E}
    (h : IsStrictlyCentralized X Y z) : IsCentralized X Y z :=
  le_of_lt h

/-- Parallel circumcentered reflection operator `PCRM_{X,Y}(z) = circ(z, R_X z, R_Y z)`. -/
noncomputable def pcrmOp (X Y : Set E) (z : E) : E :=
  circumcenter z (reflector X z) (reflector Y z)

/-- Supporting halfspace `S_C^z = {w | ⟪w - P_C z, z - P_C z⟫ ≤ 0}`. -/
def projHalfspace (C : Set E) (z : E) : Set E :=
  {w : E | ⟪w - metricProj C z, z - metricProj C z⟫ ≤ 0}

/-- Supporting hyperplane `H_C^z = {w | ⟪w - P_C z, z - P_C z⟫ = 0}`. -/
def projHyperplane (C : Set E) (z : E) : Set E :=
  {w : E | ⟪w - metricProj C z, z - metricProj C z⟫ = 0}

lemma projHalfspace_eq_supporting (C : Set E) (z : E) :
    projHalfspace C z = {w : E | ⟪z - metricProj C z, w - metricProj C z⟫ ≤ 0} := by
  ext w; simp only [projHalfspace, Set.mem_ofPred_eq, real_inner_comm]

lemma projHyperplane_eq_supporting (C : Set E) (z : E) :
    projHyperplane C z = {w : E | ⟪z - metricProj C z, w - metricProj C z⟫ = 0} := by
  ext w; simp only [projHyperplane, Set.mem_ofPred_eq, real_inner_comm]

lemma subset_projHalfspace [CompleteSpace E] {C : Set E}
    (hC_ne : C.Nonempty) (hC_cl : IsClosed C) (hC_cvx : Convex ℝ C) (z : E) :
    C ⊆ projHalfspace C z := by
  intro w hw
  rw [projHalfspace_eq_supporting]
  exact metricProj_inner_le_zero hC_ne hC_cl hC_cvx z w hw

lemma isClosed_projHalfspace (C : Set E) (z : E) : IsClosed (projHalfspace C z) := by
  rw [projHalfspace_eq_supporting]; exact isClosed_supportingHalfspace z (metricProj C z)

lemma convex_projHalfspace (C : Set E) (z : E) : Convex ℝ (projHalfspace C z) := by
  rw [projHalfspace_eq_supporting]; exact convex_supportingHalfspace z (metricProj C z)

lemma isClosed_projHyperplane (C : Set E) (z : E) : IsClosed (projHyperplane C z) := by
  rw [projHyperplane_eq_supporting]; exact isClosed_supportingHyperplane z (metricProj C z)

lemma convex_projHyperplane (C : Set E) (z : E) : Convex ℝ (projHyperplane C z) := by
  rw [projHyperplane_eq_supporting]; exact convex_supportingHyperplane z (metricProj C z)

lemma metricProj_projHalfspace [CompleteSpace E] (C : Set E) (z : E) :
    metricProj (projHalfspace C z) z = metricProj C z := by
  rw [projHalfspace_eq_supporting]; exact metricProj_supportingHalfspace z (metricProj C z)

lemma metricProj_projHyperplane [CompleteSpace E] (C : Set E) (z : E) :
    metricProj (projHyperplane C z) z = metricProj C z := by
  rw [projHyperplane_eq_supporting]; exact metricProj_supportingHyperplane z (metricProj C z)

/-- If `z ∈ Y`, then `z` is centralized and `PCRM_{X,Y}(z) = P_X(z)`. -/
lemma pcrmOp_of_mem_right [CompleteSpace E] {X Y : Set E}
    (hY_cl : IsClosed Y) (hY_cvx : Convex ℝ Y) {z : E} (hzY : z ∈ Y) :
    IsCentralized X Y z ∧ pcrmOp X Y z = metricProj X z := by
  have hPY : metricProj Y z = z := metricProj_eq_self hY_cl hY_cvx hzY
  have hRY : reflector Y z = z := by simp only [reflector, hPY, two_smul]; abel
  constructor
  · simp [IsCentralized, hPY]
  · apply circumcenter_eq_of_isCircumcenter
    refine ⟨⟨1 / 2, 0, ?_⟩, ?_, ?_⟩
    · rw [zero_smul, add_zero, reflector_sub, smul_smul]; norm_num
    · have heq : metricProj X z - reflector X z = -(metricProj X z - z) := by
        simp only [reflector, two_smul]; abel
      rw [heq, norm_neg]
    · rw [hRY]

/-- If `z ∈ X`, then `z` is centralized and `PCRM_{X,Y}(z) = P_Y(z)`. -/
lemma pcrmOp_of_mem_left [CompleteSpace E] {X Y : Set E}
    (hX_cl : IsClosed X) (hX_cvx : Convex ℝ X) {z : E} (hzX : z ∈ X) :
    IsCentralized X Y z ∧ pcrmOp X Y z = metricProj Y z := by
  have hPX : metricProj X z = z := metricProj_eq_self hX_cl hX_cvx hzX
  have hRX : reflector X z = z := by simp only [reflector, hPX, two_smul]; abel
  constructor
  · simp [IsCentralized, hPX]
  · apply circumcenter_eq_of_isCircumcenter
    refine ⟨⟨0, 1 / 2, ?_⟩, ?_, ?_⟩
    · rw [zero_smul, add_zero, reflector_sub, smul_smul]; norm_num
    · rw [hRX]
    · have heq : metricProj Y z - reflector Y z = -(metricProj Y z - z) := by
        simp only [reflector, two_smul]; abel
      rw [heq, norm_neg]

/-- **Main characterization of centralized PCRM** (`[BehlingBelloCruzIusemSantos2024, Lemma 2.3]`,
ecCRM Lemma 2 & eq. (17)):
For closed convex sets `X, Y` with `X ∩ Y ≠ ∅`:
1. If `z` is centralized, then `PCRM_{X,Y}(z)` is a valid circumcenter and equals
   `P_{S_X^z ∩ S_Y^z}(z)`.
2. If in addition `z ∉ X` and `z ∉ Y` (in particular whenever `z` is strictly centralized),
   then `PCRM_{X,Y}(z) ∈ H_X^z ∩ H_Y^z` and `PCRM_{X,Y}(z) = P_{H_X^z ∩ H_Y^z}(z)`. -/
theorem pcrmOp_eq_proj_halfspaces [CompleteSpace E] {X Y : Set E}
    (hX_cl : IsClosed X) (hX_cvx : Convex ℝ X)
    (hY_cl : IsClosed Y) (hY_cvx : Convex ℝ Y)
    (hS_ne : (X ∩ Y).Nonempty) {z : E} (hcent : IsCentralized X Y z) :
    pcrmOp X Y z = metricProj (projHalfspace X z ∩ projHalfspace Y z) z ∧
    (z ∉ X → z ∉ Y →
      pcrmOp X Y z ∈ projHyperplane X z ∩ projHyperplane Y z ∧
      pcrmOp X Y z = metricProj (projHyperplane X z ∩ projHyperplane Y z) z) := by
  obtain ⟨s₀, hs₀X, hs₀Y⟩ := hS_ne
  have hX_ne : X.Nonempty := ⟨s₀, hs₀X⟩
  have hY_ne : Y.Nonempty := ⟨s₀, hs₀Y⟩
  have hSX_cl : IsClosed (projHalfspace X z) := isClosed_projHalfspace X z
  have hSX_cvx : Convex ℝ (projHalfspace X z) := convex_projHalfspace X z
  have hSY_cl : IsClosed (projHalfspace Y z) := isClosed_projHalfspace Y z
  have hSY_cvx : Convex ℝ (projHalfspace Y z) := convex_projHalfspace Y z
  have hS_sub : X ∩ Y ⊆ projHalfspace X z ∩ projHalfspace Y z :=
    fun w hw => ⟨subset_projHalfspace hX_ne hX_cl hX_cvx z hw.1,
      subset_projHalfspace hY_ne hY_cl hY_cvx z hw.2⟩
  have hH_ne : (projHalfspace X z ∩ projHalfspace Y z).Nonempty := ⟨s₀, hS_sub ⟨hs₀X, hs₀Y⟩⟩
  set u := metricProj X z - z
  set v := metricProj Y z - z
  have huv_le : ⟪u, v⟫ ≤ 0 := by
    have h1 : z - metricProj X z = -u := by simp only [u]; abel
    have h2 : z - metricProj Y z = -v := by simp only [v]; abel
    have h3 : ⟪z - metricProj X z, z - metricProj Y z⟫ ≤ 0 := hcent
    rw [h1, h2, inner_neg_left, inner_neg_right, neg_neg] at h3
    exact h3
  by_cases hzX : z ∈ X
  · have hPX : metricProj X z = z := metricProj_eq_self hX_cl hX_cvx hzX
    have hSX_univ : projHalfspace X z = Set.univ := by
      ext w; simp [projHalfspace, hPX]
    have hp_eq := (pcrmOp_of_mem_left (Y := Y) hX_cl hX_cvx hzX).2
    refine ⟨?_, fun hn _ => absurd hzX hn⟩
    rw [hp_eq, hSX_univ, Set.univ_inter, metricProj_projHalfspace]
  · by_cases hzY : z ∈ Y
    · have hPY : metricProj Y z = z := metricProj_eq_self hY_cl hY_cvx hzY
      have hSY_univ : projHalfspace Y z = Set.univ := by
        ext w; simp [projHalfspace, hPY]
      have hp_eq := (pcrmOp_of_mem_right (X := X) hY_cl hY_cvx hzY).2
      refine ⟨?_, fun _ hn => absurd hzY hn⟩
      rw [hp_eq, hSY_univ, Set.inter_univ, metricProj_projHalfspace]
    · -- Both z ∉ X and z ∉ Y, so u ≠ 0 and v ≠ 0!
      have hu0 : u ≠ 0 := by
        intro h0
        have heq : metricProj X z = z := sub_eq_zero.mp h0
        exact hzX (heq ▸ metricProj_mem hX_ne hX_cl hX_cvx z)
      have hv0 : v ≠ 0 := by
        intro h0
        have heq : metricProj Y z = z := sub_eq_zero.mp h0
        exact hzY (heq ▸ metricProj_mem hY_ne hY_cl hY_cvx z)
      have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0)
      have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv0)
      -- Gram determinant D = ‖u‖^2 ‖v‖^2 - ⟪u, v⟫^2 > 0!
      set D := ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2
      have hD_nonneg : 0 ≤ D := by
        have hcs : |⟪u, v⟫| ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
        have hsq : ⟪u, v⟫ ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
          rw [← sq_abs ⟪u, v⟫]
          exact sq_le_sq'
            (by linarith [abs_nonneg ⟪u, v⟫, mul_nonneg (norm_nonneg u) (norm_nonneg v)]) hcs
        simp only [D]; nlinarith
      have hD_pos : 0 < D := by
        by_contra hD0
        have hDeq : D = 0 := le_antisymm (not_lt.mp hD0) hD_nonneg
        have huv_neg : ⟪u, v⟫ < 0 := by
          rcases eq_or_lt_of_le huv_le with heq0 | hlt0
          · simp only [D, heq0] at hDeq
            nlinarith [mul_pos hu_pos hv_pos]
          · exact hlt0
        have hcol_sq : ‖(‖u‖ ^ 2) • v - ⟪u, v⟫ • u‖ ^ 2 = 0 := by
          rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (sq_nonneg _),
            Real.norm_eq_abs, inner_smul_left, inner_smul_right]
          simp only [conj_trivial, mul_pow, sq_abs]
          rw [real_inner_comm u v]
          have hcalc : (‖u‖ ^ 2) ^ 2 * ‖v‖ ^ 2 - 2 * (‖u‖ ^ 2 * (⟪u, v⟫ * ⟪u, v⟫)) +
              ⟪u, v⟫ ^ 2 * ‖u‖ ^ 2 = ‖u‖ ^ 2 * D := by simp only [D]; ring
          rw [hcalc, hDeq, mul_zero]
        have hcol : (‖u‖ ^ 2) • v = ⟪u, v⟫ • u := by
          have h0 : ‖(‖u‖ ^ 2) • v - ⟪u, v⟫ • u‖ = 0 := by
            nlinarith [norm_nonneg ((‖u‖ ^ 2) • v - ⟪u, v⟫ • u)]
          exact sub_eq_zero.mp (norm_eq_zero.mp h0)
        set t := ⟪u, v⟫ / ‖u‖ ^ 2
        have ht_neg : t < 0 := div_neg_of_neg_of_pos huv_neg hu_pos
        have hv_eq : v = t • u := by
          have h1 : (‖u‖ ^ 2)⁻¹ • ((‖u‖ ^ 2) • v) = (‖u‖ ^ 2)⁻¹ • (⟪u, v⟫ • u) :=
            congrArg ((‖u‖ ^ 2)⁻¹ • ·) hcol
          rw [smul_smul, smul_smul, inv_mul_cancel₀ (ne_of_gt hu_pos), one_smul] at h1
          simpa [t, div_eq_inv_mul] using h1
        have hu_s : ‖u‖ ^ 2 ≤ ⟪u, s₀ - z⟫ := by
          have h1 := metricProj_inner_le_zero hX_ne hX_cl hX_cvx z s₀ hs₀X
          have h2 : z - metricProj X z = -u := by simp only [u]; abel
          have h3 : s₀ - metricProj X z = (s₀ - z) - u := by simp only [u]; abel
          rw [h2, h3, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at h1
          linarith
        have hv_s : ‖v‖ ^ 2 ≤ ⟪v, s₀ - z⟫ := by
          have h1 := metricProj_inner_le_zero hY_ne hY_cl hY_cvx z s₀ hs₀Y
          have h2 : z - metricProj Y z = -v := by simp only [v]; abel
          have h3 : s₀ - metricProj Y z = (s₀ - z) - v := by simp only [v]; abel
          rw [h2, h3, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at h1
          linarith
        rw [hv_eq, inner_smul_left] at hv_s
        simp only [conj_trivial] at hv_s
        have hneg_prod : t * ⟪u, s₀ - z⟫ < 0 :=
          mul_neg_of_neg_of_pos ht_neg (lt_of_lt_of_le hu_pos hu_s)
        linarith [sq_nonneg ‖t • u‖]
      -- Explicit circumcenter c = z + α • u + β • v with α > 0, β > 0!
      set α := ‖v‖ ^ 2 * (‖u‖ ^ 2 - ⟪u, v⟫) / D
      set β := ‖u‖ ^ 2 * (‖v‖ ^ 2 - ⟪u, v⟫) / D
      have hα_pos : 0 < α := div_pos (mul_pos hv_pos (by linarith)) hD_pos
      have hβ_pos : 0 < β := div_pos (mul_pos hu_pos (by linarith)) hD_pos
      set c := z + α • u + β • v
      have hc_sub : c - z = α • u + β • v := by simp only [c]; abel
      have hD_ne : D ≠ 0 := ne_of_gt hD_pos
      have hEq_u : ⟪c - z, u⟫ = ‖u‖ ^ 2 := by
        rw [hc_sub, inner_add_left, inner_smul_left, inner_smul_left,
          real_inner_self_eq_norm_sq, real_inner_comm u v]
        simp only [conj_trivial, α, β]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD_ne]
        simp only [D]; ring
      have hEq_v : ⟪c - z, v⟫ = ‖v‖ ^ 2 := by
        rw [hc_sub, inner_add_left, inner_smul_left, inner_smul_left,
          real_inner_self_eq_norm_sq]
        simp only [conj_trivial, α, β]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD_ne]
        simp only [D]; ring
      have hRX : reflector X z - z = (2 : ℝ) • u := reflector_sub X z
      have hRY : reflector Y z - z = (2 : ℝ) • v := reflector_sub Y z
      have hisc : IsCircumcenter z (reflector X z) (reflector Y z) c := by
        refine ⟨⟨α / 2, β / 2, ?_⟩, ?_, ?_⟩
        · rw [hRX, hRY, smul_smul, smul_smul]
          have h1 : α / 2 * 2 = α := by ring
          have h2 : β / 2 * 2 = β := by ring
          rw [h1, h2]
        · have hsq : ‖c - reflector X z‖ ^ 2 = ‖c - z‖ ^ 2 := by
            have heq : c - reflector X z = (c - z) - (2 : ℝ) • u := by rw [← hRX]; abel
            rw [heq, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg zero_le_two,
              mul_pow, hEq_u]
            ring
          nlinarith [norm_nonneg (c - z), norm_nonneg (c - reflector X z)]
        · have hsq : ‖c - reflector Y z‖ ^ 2 = ‖c - z‖ ^ 2 := by
            have heq : c - reflector Y z = (c - z) - (2 : ℝ) • v := by rw [← hRY]; abel
            rw [heq, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg zero_le_two,
              mul_pow, hEq_v]
            ring
          nlinarith [norm_nonneg (c - z), norm_nonneg (c - reflector Y z)]
      have hpcrm_eq : pcrmOp X Y z = c := circumcenter_eq_of_isCircumcenter hisc
      -- Verify c ∈ H_X^z ∩ H_Y^z ⊆ S_X^z ∩ S_Y^z
      have hc_HX : c ∈ projHyperplane X z := by
        show ⟪c - metricProj X z, z - metricProj X z⟫ = 0
        have h1 : c - metricProj X z = (c - z) - u := by simp only [u]; abel
        have h2 : z - metricProj X z = -u := by simp only [u]; abel
        rw [h1, h2, inner_neg_right, inner_sub_left, real_inner_self_eq_norm_sq, hEq_u, sub_self,
          neg_zero]
      have hc_HY : c ∈ projHyperplane Y z := by
        show ⟪c - metricProj Y z, z - metricProj Y z⟫ = 0
        have h1 : c - metricProj Y z = (c - z) - v := by simp only [v]; abel
        have h2 : z - metricProj Y z = -v := by simp only [v]; abel
        rw [h1, h2, inner_neg_right, inner_sub_left, real_inner_self_eq_norm_sq, hEq_v, sub_self,
          neg_zero]
      have hc_SX : c ∈ projHalfspace X z := le_of_eq hc_HX
      have hc_SY : c ∈ projHalfspace Y z := le_of_eq hc_HY
      -- Variational inequality for every w ∈ S_X^z ∩ S_Y^z:
      have hvar : ∀ w ∈ projHalfspace X z ∩ projHalfspace Y z, ⟪z - c, w - c⟫ ≤ 0 := by
        intro w ⟨hwX, hwY⟩
        have hu_wc : 0 ≤ ⟪u, w - c⟫ := by
          have hsplit : w - c = (w - metricProj X z) + (u - (c - z)) := by simp only [u]; abel
          rw [hsplit, inner_add_right, inner_sub_right u u (c - z), real_inner_self_eq_norm_sq,
            real_inner_comm (c - z) u, hEq_u, sub_self, add_zero]
          have h1 : ⟪w - metricProj X z, z - metricProj X z⟫ ≤ 0 := hwX
          have h2 : z - metricProj X z = -u := by simp only [u]; abel
          rw [h2, inner_neg_right, real_inner_comm] at h1
          linarith
        have hv_wc : 0 ≤ ⟪v, w - c⟫ := by
          have hsplit : w - c = (w - metricProj Y z) + (v - (c - z)) := by simp only [v]; abel
          rw [hsplit, inner_add_right, inner_sub_right v v (c - z), real_inner_self_eq_norm_sq,
            real_inner_comm (c - z) v, hEq_v, sub_self, add_zero]
          have h1 : ⟪w - metricProj Y z, z - metricProj Y z⟫ ≤ 0 := hwY
          have h2 : z - metricProj Y z = -v := by simp only [v]; abel
          rw [h2, inner_neg_right, real_inner_comm] at h1
          linarith
        have hneg : z - c = -(c - z) := by abel
        rw [hneg, hc_sub, inner_neg_left, inner_add_left, inner_smul_left, inner_smul_left]
        simp only [conj_trivial]
        nlinarith
      refine ⟨?_, fun _ _ => ⟨?_, ?_⟩⟩
      · rw [hpcrm_eq]
        exact (eq_metricProj_of_inner_le_zero hH_ne (hSX_cl.inter hSY_cl)
          (hSX_cvx.inter hSY_cvx) ⟨hc_SX, hc_SY⟩ hvar).symm
      · rw [hpcrm_eq]; exact ⟨hc_HX, hc_HY⟩
      · rw [hpcrm_eq]
        have hHH_ne : (projHyperplane X z ∩ projHyperplane Y z).Nonempty := ⟨c, hc_HX, hc_HY⟩
        exact (eq_metricProj_of_inner_le_zero hHH_ne
          ((isClosed_projHyperplane X z).inter (isClosed_projHyperplane Y z))
          ((convex_projHyperplane X z).inter (convex_projHyperplane Y z))
          ⟨hc_HX, hc_HY⟩
          (fun w ⟨hwX, hwY⟩ => hvar w ⟨le_of_eq hwX, le_of_eq hwY⟩)).symm

/-- Strictly centralized points lie outside both `X` and `Y`, hence `PCRM_{X,Y}(z)` lies in
`H_X^z ∩ H_Y^z` and equals both `P_{S_X^z ∩ S_Y^z}(z)` and `P_{H_X^z ∩ H_Y^z}(z)`. -/
lemma pcrmOp_eq_proj_hyperplanes_of_strict [CompleteSpace E] {X Y : Set E}
    (hX_cl : IsClosed X) (hX_cvx : Convex ℝ X)
    (hY_cl : IsClosed Y) (hY_cvx : Convex ℝ Y)
    (hS_ne : (X ∩ Y).Nonempty) {z : E} (hstrict : IsStrictlyCentralized X Y z) :
    z ∉ X ∧ z ∉ Y ∧
    pcrmOp X Y z ∈ projHyperplane X z ∩ projHyperplane Y z ∧
    pcrmOp X Y z = metricProj (projHyperplane X z ∩ projHyperplane Y z) z := by
  have hzX : z ∉ X := by
    intro hmem
    have hPX : metricProj X z = z := metricProj_eq_self hX_cl hX_cvx hmem
    have hlt : ⟪z - metricProj X z, z - metricProj Y z⟫ < 0 := hstrict
    simp [hPX] at hlt
  have hzY : z ∉ Y := by
    intro hmem
    have hPY : metricProj Y z = z := metricProj_eq_self hY_cl hY_cvx hmem
    have hlt : ⟪z - metricProj X z, z - metricProj Y z⟫ < 0 := hstrict
    simp [hPY] at hlt
  obtain ⟨_, hhyper⟩ :=
    pcrmOp_eq_proj_halfspaces hX_cl hX_cvx hY_cl hY_cvx hS_ne hstrict.isCentralized
  obtain ⟨hmem, heq⟩ := hhyper hzX hzY
  exact ⟨hzX, hzY, hmem, heq⟩

/-- **Slater interiority implies local Lipschitz error bound**:
If `X, Y` are closed convex sets and `interior (X ∩ Y)` is nonempty, then on any ball
`Metric.ball zbar R` (`R > 0`) there exists `ω ∈ (0, 1)` such that
`ω * dist(z, X ∩ Y) ≤ maxGap X Y z` for all `z ∈ Metric.ball zbar R`. -/
theorem slater_localErrorBound [CompleteSpace E] {X Y : Set E}
    (hX_cl : IsClosed X) (hX_cvx : Convex ℝ X)
    (hY_cl : IsClosed Y) (hY_cvx : Convex ℝ Y)
    (hint : (interior (X ∩ Y)).Nonempty) (zbar : E) {R : ℝ} (hR : 0 < R) :
    ∃ ω : ℝ, 0 < ω ∧ ω < 1 ∧
      ∀ z ∈ Metric.ball zbar R, ω * Metric.infDist z (X ∩ Y) ≤ maxGap X Y z := by
  obtain ⟨xint, hxint⟩ := hint
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hxint
  obtain ⟨ρ, hρ, hball⟩ := hxint
  have hX_ne : X.Nonempty := ⟨xint, (hball (Metric.mem_ball_self hρ)).1⟩
  have hY_ne : Y.Nonempty := ⟨xint, (hball (Metric.mem_ball_self hρ)).2⟩
  set M := ‖zbar - xint‖ + R + 1
  have hM_pos : 0 < M := by linarith [norm_nonneg (zbar - xint)]
  set ω := min (1 / 2 : ℝ) (ρ / (2 * M))
  have hω0 : 0 < ω := lt_min (by norm_num) (div_pos hρ (mul_pos two_pos hM_pos))
  have hω1 : ω < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨ω, hω0, hω1, fun z hz => ?_⟩
  set δ := maxGap X Y z
  by_cases hδ0 : δ = 0
  · have hzS : z ∈ X ∩ Y := (maxGap_eq_zero_iff hX_ne hY_ne hX_cl hY_cl z).mp hδ0
    rw [Metric.infDist_zero_of_mem hzS, mul_zero]
    exact maxGap_nonneg X Y z
  · have hδ_pos : 0 < δ := lt_of_le_of_ne (maxGap_nonneg X Y z) (Ne.symm hδ0)
    set t := δ / (δ + ρ / 2)
    have ht0 : 0 < t := div_pos hδ_pos (by linarith)
    have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    set w := (1 - t) • z + t • xint
    have hratio : (1 - t) / t = ρ / (2 * δ) := by
      simp only [t]
      have hne1 : δ + ρ / 2 ≠ 0 := by linarith
      have hne2 : δ ≠ 0 := ne_of_gt hδ_pos
      field_simp; ring
    -- Show w ∈ X and w ∈ Y using convexity and B(xint, ρ) ⊆ X ∩ Y:
    have hw_mem : ∀ {C : Set E}, (C.Nonempty) → IsClosed C → Convex ℝ C →
        Metric.ball xint ρ ⊆ C → Metric.infDist z C ≤ δ → w ∈ C := by
      intro C hC_ne hC_cl hC_cvx hballC hdistC
      set pC := metricProj C z
      have hpC : pC ∈ C := metricProj_mem hC_ne hC_cl hC_cvx z
      set q := xint + ((1 - t) / t) • (z - pC)
      have hq_ball : q ∈ Metric.ball xint ρ := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : q - xint = ((1 - t) / t) • (z - pC) := by simp only [q]; abel
        rw [hsub, norm_smul, Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr (le_of_lt ht1)) (le_of_lt ht0)),
          hratio, metricProj_norm_eq_infDist hC_ne hC_cl hC_cvx z]
        calc ρ / (2 * δ) * Metric.infDist z C
            ≤ ρ / (2 * δ) * δ := mul_le_mul_of_nonneg_left hdistC (by positivity)
          _ = ρ / 2 := by field_simp [ne_of_gt hδ_pos]
          _ < ρ := half_lt_self hρ
      have hqC : q ∈ C := hballC hq_ball
      have hw_eq : w = (1 - t) • pC + t • q := by
        simp only [w, q, smul_add, smul_smul, mul_div_cancel₀ _ (ne_of_gt ht0), smul_sub]
        abel
      rw [hw_eq]
      exact hC_cvx hpC hqC (sub_nonneg.mpr (le_of_lt ht1)) (le_of_lt ht0) (sub_add_cancel 1 t)
    have hwX : w ∈ X := hw_mem hX_ne hX_cl hX_cvx (hball.trans Set.inter_subset_left) (le_max_left _ _)
    have hwY : w ∈ Y := hw_mem hY_ne hY_cl hY_cvx (hball.trans Set.inter_subset_right) (le_max_right _ _)
    have hdist_le : Metric.infDist z (X ∩ Y) ≤ t * ‖z - xint‖ := by
      have h1 : Metric.infDist z (X ∩ Y) ≤ ‖z - w‖ := by
        rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem ⟨hwX, hwY⟩
      have hzw : z - w = t • (z - xint) := by
        simp only [w, sub_smul, one_smul, smul_sub]; abel
      rw [hzw, norm_smul, Real.norm_of_nonneg (le_of_lt ht0)] at h1
      exact h1
    have hnorm_le : ‖z - xint‖ ≤ M := by
      have hz_dist : ‖z - zbar‖ < R := by rwa [Metric.mem_ball, dist_eq_norm] at hz
      have htri : ‖z - xint‖ ≤ ‖z - zbar‖ + ‖zbar - xint‖ := by
        have heq : z - xint = (z - zbar) + (zbar - xint) := by abel
        rw [heq]; exact norm_add_le _ _
      simp only [M]; linarith
    have ht_le : t ≤ (2 / ρ) * δ := by
      simp only [t]
      have h1 : ρ / 2 ≤ δ + ρ / 2 := by linarith
      have h2 := (div_le_div_iff_of_pos_left hδ_pos (by linarith) (half_pos hρ)).mpr h1
      have heq : δ / (ρ / 2) = (2 / ρ) * δ := by field_simp [ne_of_gt hρ]
      linarith
    have hω_le : ω ≤ ρ / (2 * M) := min_le_right _ _
    calc ω * Metric.infDist z (X ∩ Y)
        ≤ (ρ / (2 * M)) * (t * ‖z - xint‖) :=
          mul_le_mul hω_le hdist_le Metric.infDist_nonneg (by positivity)
      _ ≤ (ρ / (2 * M)) * (((2 / ρ) * δ) * M) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul ht_le hnorm_le (norm_nonneg _) (by positivity)
      _ = δ := by field_simp [ne_of_gt hρ, ne_of_gt hM_pos]

end CentralizedPCRM

end Common
