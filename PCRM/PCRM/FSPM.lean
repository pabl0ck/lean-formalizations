import Common.Affine
import Common.Circumcenter

/-!
# Family of Simultaneous Projection Methods (F-SPM) (`PCRM.FSPM`)

This module formalizes Section 2 of Barros, Behling, Guigues & Santos
(*Parallelizing the Circumcentered-Reflection Method*, `PCRM/manuscript.tex`):

* `affInter U`: intersection `S = ⋂_i U_i` of `m` affine subspaces in a finite-dimensional
  real inner product space `E`.
* `pcrmPts U x`: the `m + 1` points `(x, R_{U_1} x, …, R_{U_m} x)`.
* `reflectAffineHull U x` (`W_x`): the affine hull `aff{x, R_{U_1} x, …, R_{U_m} x}`, together
  with the equality `reflectAffineHull_eq_projAffineHull` showing
  `W_x = aff{x, P_{U_1} x, …, P_{U_m} x}`.
* `FSPMWeights m` and `fspmOp w U`: the F-SPM operator
  `T_w(x) = p_0 • x + ∑_i p_i • P_{U_i}(x)` with `p_0 ≥ 0`, `p_i > 0`, `p_0 + ∑_i p_i = 1`,
  including special cases `FSPMWeights.uniform` and `FSPMWeights.cimmino`.
* **Lemma 5** (`metricProj_inter_of_mem_reflectAffineHull`): `∀ w ∈ W_x, P_S(w) = P_S(x)`.
* **Lemma 6** (`fspmOp_mem_reflectAffineHull`, `metricProj_fspmOp_iterate`):
  `T_w(x) ∈ W_x` and `P_S(T_w^[k](x)) = P_S(x)` for all `k`.
* **Theorem 7** (`fspmOp_one_step_contraction`, `fspmOp_linear_convergence`):
  linear convergence of F-SPM to `P_S(x)` with rate `r_F = √(1 - p_min / r_m^2) ∈ (0, 1)`.
* Optimal uniform one-step contraction factor `contractionFactor` (`q_F(w)` in eq. (4)).
-/

open Set Metric Filter Topology BigOperators Finset
open scoped RealInnerProductSpace Classical

namespace PCRM

open Common

section AffineInter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Intersection of `m` affine subspaces as an `AffineSubspace ℝ E`. -/
def affInter {m : ℕ} (U : Fin m → AffineSubspace ℝ E) : AffineSubspace ℝ E :=
  ⨅ i : Fin m, U i

lemma mem_affInter_iff {m : ℕ} (U : Fin m → AffineSubspace ℝ E) (x : E) :
    x ∈ affInter U ↔ ∀ i : Fin m, x ∈ U i := by
  constructor
  · intro hx i
    exact iInf_le U i hx
  · intro hx
    have hle : AffineSubspace.mk' x ⊥ ≤ affInter U := by
      refine le_iInf fun i => ?_
      intro y hy
      rw [AffineSubspace.mem_mk'] at hy
      have hyx : y = x := sub_eq_zero.mp (by simpa [vsub_eq_sub] using hy)
      rw [hyx]
      exact hx i
    exact hle (AffineSubspace.self_mem_mk' x ⊥)

lemma affInter_coe {m : ℕ} (U : Fin m → AffineSubspace ℝ E) :
    (affInter U : Set E) = interSet (fun i => (U i : Set E)) := by
  ext x
  simp only [SetLike.mem_coe, interSet, Set.mem_iInter]
  exact mem_affInter_iff U x

lemma affInter_isClosed [FiniteDimensional ℝ E] {m : ℕ} (U : Fin m → AffineSubspace ℝ E) :
    IsClosed (affInter U : Set E) :=
  affineSubspace_isClosed (affInter U)

lemma affInter_convex {m : ℕ} (U : Fin m → AffineSubspace ℝ E) :
    Convex ℝ (affInter U : Set E) :=
  (affInter U).convex

/-- The `m + 1` points `(x, R_{U_1} x, …, R_{U_m} x)` whose affine hull is `W_x`. -/
noncomputable def pcrmPts {m : ℕ} (U : Fin m → AffineSubspace ℝ E) (x : E) : Fin (m + 1) → E :=
  Fin.cases x (fun i => reflector (U i : Set E) x)

@[simp] lemma pcrmPts_zero {m : ℕ} (U : Fin m → AffineSubspace ℝ E) (x : E) :
    pcrmPts U x 0 = x := by
  simp [pcrmPts]

@[simp] lemma pcrmPts_succ {m : ℕ} (U : Fin m → AffineSubspace ℝ E) (x : E) (i : Fin m) :
    pcrmPts U x i.succ = reflector (U i : Set E) x := by
  simp [pcrmPts]

/-- The affine subspace `W_x = aff{x, R_{U_1} x, …, R_{U_m} x}`. -/
noncomputable def reflectAffineHull {m : ℕ} (U : Fin m → AffineSubspace ℝ E) (x : E) :
    AffineSubspace ℝ E :=
  affineSpan ℝ (Set.range (pcrmPts U x))

lemma self_mem_reflectAffineHull {m : ℕ} (U : Fin m → AffineSubspace ℝ E) (x : E) :
    x ∈ reflectAffineHull U x := by
  apply subset_affineSpan ℝ
  exact ⟨0, pcrmPts_zero U x⟩

lemma reflector_mem_reflectAffineHull {m : ℕ} (U : Fin m → AffineSubspace ℝ E) (x : E)
    (i : Fin m) : reflector (U i : Set E) x ∈ reflectAffineHull U x := by
  apply subset_affineSpan ℝ
  exact ⟨i.succ, pcrmPts_succ U x i⟩

lemma reflectAffineHull_nonempty {m : ℕ} (U : Fin m → AffineSubspace ℝ E) (x : E) :
    (reflectAffineHull U x : Set E).Nonempty :=
  ⟨x, self_mem_reflectAffineHull U x⟩

lemma reflectAffineHull_isClosed [FiniteDimensional ℝ E] {m : ℕ}
    (U : Fin m → AffineSubspace ℝ E) (x : E) :
    IsClosed (reflectAffineHull U x : Set E) :=
  affineSubspace_isClosed (reflectAffineHull U x)

lemma metricProj_mem_reflectAffineHull {m : ℕ} (U : Fin m → AffineSubspace ℝ E) (x : E)
    (i : Fin m) : metricProj (U i : Set E) x ∈ reflectAffineHull U x := by
  have heq : metricProj (U i : Set E) x =
      (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • reflector (U i : Set E) x := by
    simp only [reflector, smul_sub, smul_smul]; norm_num
  rw [heq]
  have hsum := affineSubspace_sum_mem (A := reflectAffineHull U x)
    (I := (Finset.univ : Finset (Fin 2)))
    (w := ![1 / 2, 1 / 2])
    (y := ![x, reflector (U i : Set E) x])
    (by
      intro j _
      fin_cases j
      · exact self_mem_reflectAffineHull U x
      · exact reflector_mem_reflectAffineHull U x i)
    (by simp [Fin.sum_univ_two]; norm_num)
  simpa [Fin.sum_univ_two] using hsum

/-- `W_x = aff{x, R_{U_1} x, …, R_{U_m} x} = aff{x, P_{U_1} x, …, P_{U_m} x}`. -/
lemma reflectAffineHull_eq_projAffineHull {m : ℕ} (U : Fin m → AffineSubspace ℝ E) (x : E) :
    reflectAffineHull U x =
      affineSpan ℝ (Set.range (Fin.cases x (fun i : Fin m => metricProj (U i : Set E) x))) := by
  apply le_antisymm
  · rw [reflectAffineHull, affineSpan_le]
    rintro _ ⟨j, rfl⟩
    refine Fin.cases ?_ ?_ j
    · rw [pcrmPts_zero]
      exact subset_affineSpan ℝ _ ⟨(0 : Fin (m + 1)), by simp⟩
    · intro i
      rw [pcrmPts_succ]
      have hx_mem : x ∈ affineSpan ℝ
          (Set.range (Fin.cases x (fun k : Fin m => metricProj (U k : Set E) x))) :=
        subset_affineSpan ℝ _ ⟨(0 : Fin (m + 1)), by simp⟩
      have hp_mem : metricProj (U i : Set E) x ∈ affineSpan ℝ
          (Set.range (Fin.cases x (fun k : Fin m => metricProj (U k : Set E) x))) :=
        subset_affineSpan ℝ _ ⟨i.succ, by simp⟩
      have hsum := affineSubspace_sum_mem
        (A := affineSpan ℝ (Set.range (Fin.cases x (fun k : Fin m => metricProj (U k : Set E) x))))
        (I := (Finset.univ : Finset (Fin 2)))
        (w := ![2, -1])
        (y := ![metricProj (U i : Set E) x, x])
        (by
          intro k _
          fin_cases k
          · exact hp_mem
          · exact hx_mem)
        (by simp [Fin.sum_univ_two]; norm_num)
      simpa [Fin.sum_univ_two, reflector, sub_eq_add_neg] using hsum
  · rw [affineSpan_le]
    rintro _ ⟨j, rfl⟩
    refine Fin.cases ?_ ?_ j
    · simpa using self_mem_reflectAffineHull U x
    · intro i
      simpa using metricProj_mem_reflectAffineHull U x i

/-- **PCRM Lemma 5** (`lemwxb`): Every point `w ∈ W_x` has the same orthogonal projection onto
`S = ⋂_i U_i` as `x`, i.e., `P_S(w) = P_S(x)`. -/
theorem metricProj_inter_of_mem_reflectAffineHull [FiniteDimensional ℝ E] {m : ℕ}
    (U : Fin m → AffineSubspace ℝ E) (hS_ne : (affInter U : Set E).Nonempty)
    {x w : E} (hw : w ∈ reflectAffineHull U x) :
    metricProj (affInter U : Set E) w = metricProj (affInter U : Set E) x := by
  have hS_cl : IsClosed (affInter U : Set E) := affInter_isClosed U
  refine metricProj_affine_of_mem_affineSpan hS_ne hS_cl (f := pcrmPts U x) ?_ hw
  intro j
  refine Fin.cases ?_ ?_ j
  · simp
  · intro i
    rw [pcrmPts_succ]
    have hinf : (U i ⊓ affInter U : AffineSubspace ℝ E) = affInter U :=
      inf_eq_right.mpr (iInf_le U i)
    have hinf_ne : ((U i ⊓ affInter U : AffineSubspace ℝ E) : Set E).Nonempty := by
      rwa [hinf]
    have h3 := (metricProj_inter_of_affine (affineSubspace_isClosed (U i)) hS_cl hinf_ne x).2
    rwa [hinf] at h3

end AffineInter

/-! ### F-SPM Weights, Operator, and Linear Convergence -/

section FSPM

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Admissible weight vector `(p_0, p_1, …, p_m)` for F-SPM:
`p_0 ≥ 0`, `p_i > 0` for all `i : Fin m`, and `p_0 + ∑_i p_i = 1`. -/
structure FSPMWeights (m : ℕ) where
  p0 : ℝ
  p : Fin m → ℝ
  p0_nonneg : 0 ≤ p0
  p_pos : ∀ i : Fin m, 0 < p i
  sum_eq_one : p0 + ∑ i : Fin m, p i = 1

/-- Minimum strictly positive projection weight `p_min = min_{i} p_i`. -/
def FSPMWeights.minWeight {m : ℕ} [NeZero m] (w : FSPMWeights m) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty w.p

lemma FSPMWeights.minWeight_pos {m : ℕ} [NeZero m] (w : FSPMWeights m) :
    0 < w.minWeight := by
  rw [FSPMWeights.minWeight, Finset.lt_inf'_iff]
  intro i _
  exact w.p_pos i

lemma FSPMWeights.minWeight_le {m : ℕ} [NeZero m] (w : FSPMWeights m) (i : Fin m) :
    w.minWeight ≤ w.p i :=
  Finset.inf'_le w.p (Finset.mem_univ i)

lemma FSPMWeights.minWeight_le_one {m : ℕ} [NeZero m] (w : FSPMWeights m) :
    w.minWeight ≤ 1 := by
  have i0 : Fin m := ⟨0, NeZero.pos m⟩
  have h1 : w.minWeight ≤ w.p i0 := w.minWeight_le i0
  have h2 : w.p i0 ≤ ∑ i : Fin m, w.p i :=
    Finset.single_le_sum (fun i _ => le_of_lt (w.p_pos i)) (Finset.mem_univ i0)
  linarith [w.p0_nonneg, w.sum_eq_one]

/-- Uniform F-SPM weights `p_0 = p_1 = … = p_m = 1 / (m + 1)`. -/
noncomputable def FSPMWeights.uniform (m : ℕ) : FSPMWeights m where
  p0 := 1 / ((m : ℝ) + 1)
  p := fun _ => 1 / ((m : ℝ) + 1)
  p0_nonneg := by positivity
  p_pos := fun _ => by positivity
  sum_eq_one := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hne : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hne]; ring

/-- Cimmino weights `p_0 = 0`, `p_i = 1 / m` (for `m ≥ 1`). -/
noncomputable def FSPMWeights.cimmino (m : ℕ) [NeZero m] : FSPMWeights m where
  p0 := 0
  p := fun _ => 1 / (m : ℝ)
  p0_nonneg := le_rfl
  p_pos := fun _ => by
    have hm : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
    positivity
  sum_eq_one := by
    simp only [zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    field_simp [hm]

/-- The F-SPM operator `T_w(x) = p_0 • x + ∑_i p_i • P_{U_i}(x)`. -/
noncomputable def fspmOp {m : ℕ} (w : FSPMWeights m)
    (U : Fin m → AffineSubspace ℝ E) (x : E) : E :=
  w.p0 • x + ∑ i : Fin m, w.p i • metricProj (U i : Set E) x

/-- Every point `s ∈ S = ⋂_i U_i` is a fixed point of `fspmOp w U`. -/
lemma fspmOp_eq_self_of_mem [FiniteDimensional ℝ E] {m : ℕ} (w : FSPMWeights m)
    (U : Fin m → AffineSubspace ℝ E) {s : E} (hs : s ∈ affInter U) :
    fspmOp w U s = s := by
  simp only [fspmOp]
  have hproj : ∀ i : Fin m, metricProj (U i : Set E) s = s := fun i =>
    metricProj_eq_self (affineSubspace_isClosed (U i)) (U i).convex ((mem_affInter_iff U s).mp hs i)
  simp only [hproj, ← Finset.sum_smul, ← add_smul, w.sum_eq_one, one_smul]

/-- **PCRM Lemma 6 (i)** (`proptsm`): `T_w(x) ∈ W_x`. -/
theorem fspmOp_mem_reflectAffineHull {m : ℕ} (w : FSPMWeights m)
    (U : Fin m → AffineSubspace ℝ E) (x : E) :
    fspmOp w U x ∈ reflectAffineHull U x := by
  let coeff : Fin (m + 1) → ℝ :=
    Fin.cases (w.p0 + (1 / 2 : ℝ) * ∑ i : Fin m, w.p i) (fun i => (1 / 2 : ℝ) * w.p i)
  have hsum_coeff : ∑ j : Fin (m + 1), coeff j = 1 := by
    rw [Fin.sum_univ_succ]
    simp only [coeff, Fin.cases_zero, Fin.cases_succ, ← Finset.mul_sum]
    linarith [w.sum_eq_one]
  have hmem : ∑ j : Fin (m + 1), coeff j • pcrmPts U x j ∈ reflectAffineHull U x :=
    affineSubspace_sum_mem
      (fun j _ => show pcrmPts U x j ∈ affineSpan ℝ (Set.range (pcrmPts U x)) from
        subset_affineSpan ℝ _ (Set.mem_range_self j)) hsum_coeff
  have heq : ∑ j : Fin (m + 1), coeff j • pcrmPts U x j = fspmOp w U x := by
    rw [Fin.sum_univ_succ]
    simp only [coeff, Fin.cases_zero, Fin.cases_succ, pcrmPts_zero, pcrmPts_succ, fspmOp]
    have hP : ∀ i : Fin m, w.p i • metricProj (U i : Set E) x =
        ((1 / 2 : ℝ) * w.p i) • x + ((1 / 2 : ℝ) * w.p i) • reflector (U i : Set E) x := by
      intro i
      have h1 : metricProj (U i : Set E) x =
          (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • reflector (U i : Set E) x := by
        simp only [reflector, smul_sub, smul_smul]; norm_num
      rw [h1, smul_add, smul_smul, smul_smul, mul_comm (w.p i) (1 / 2 : ℝ)]
    simp only [hP, Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.mul_sum, add_smul]
    abel
  rwa [heq] at hmem

/-- **PCRM Lemma 6 (ii)** (one step): `P_S(T_w(x)) = P_S(x)`. -/
lemma metricProj_fspmOp [FiniteDimensional ℝ E] {m : ℕ} (w : FSPMWeights m)
    (U : Fin m → AffineSubspace ℝ E) (hS_ne : (affInter U : Set E).Nonempty) (x : E) :
    metricProj (affInter U : Set E) (fspmOp w U x) = metricProj (affInter U : Set E) x :=
  metricProj_inter_of_mem_reflectAffineHull U hS_ne (fspmOp_mem_reflectAffineHull w U x)

/-- **PCRM Lemma 6 (ii)** (all iterates): `P_S(T_w^[k](x)) = P_S(x)` for every `k : ℕ`. -/
theorem metricProj_fspmOp_iterate [FiniteDimensional ℝ E] {m : ℕ} (w : FSPMWeights m)
    (U : Fin m → AffineSubspace ℝ E) (hS_ne : (affInter U : Set E).Nonempty) (x : E) (k : ℕ) :
    metricProj (affInter U : Set E) ((fspmOp w U)^[k] x) = metricProj (affInter U : Set E) x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', metricProj_fspmOp w U hS_ne, ih]

/-- Convexity of `‖·‖^2` on finite weighted sums:
`‖a₀ • v₀ + ∑_i a_i • v_i‖^2 ≤ a₀ * ‖v₀‖^2 + ∑_i a_i * ‖v_i‖^2`. -/
lemma norm_sq_convex_combo_le {m : ℕ} {a0 : ℝ} {a : Fin m → ℝ}
    (ha0 : 0 ≤ a0) (ha : ∀ i, 0 ≤ a i) (hsum : a0 + ∑ i : Fin m, a i = 1)
    (v0 : E) (v : Fin m → E) :
    ‖a0 • v0 + ∑ i : Fin m, a i • v i‖ ^ 2 ≤
      a0 * ‖v0‖ ^ 2 + ∑ i : Fin m, a i * ‖v i‖ ^ 2 := by
  set z := a0 • v0 + ∑ i : Fin m, a i • v i
  have hnonneg : 0 ≤ a0 * ‖v0 - z‖ ^ 2 + ∑ i : Fin m, a i * ‖v i - z‖ ^ 2 :=
    add_nonneg (mul_nonneg ha0 (sq_nonneg _))
      (Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (sq_nonneg _))
  have hexpand : a0 * ‖v0 - z‖ ^ 2 + ∑ i : Fin m, a i * ‖v i - z‖ ^ 2 =
      (a0 * ‖v0‖ ^ 2 + ∑ i : Fin m, a i * ‖v i‖ ^ 2) - ‖z‖ ^ 2 := by
    simp only [norm_sub_sq_real, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul]
    have hinner : a0 * (2 * ⟪v0, z⟫) + ∑ i : Fin m, a i * (2 * ⟪v i, z⟫) = 2 * ‖z‖ ^ 2 := by
      have h1 : a0 * (2 * ⟪v0, z⟫) + ∑ i : Fin m, a i * (2 * ⟪v i, z⟫) =
          2 * (a0 * ⟪v0, z⟫ + ∑ i : Fin m, a i * ⟪v i, z⟫) := by
        rw [mul_add, Finset.mul_sum]; congr 1
        · ring
        · apply Finset.sum_congr rfl; intro i _; ring
      rw [h1, ← real_inner_self_eq_norm_sq z]
      congr 1
      have h2 : ⟪z, z⟫ = a0 * ⟪v0, z⟫ + ∑ i : Fin m, a i * ⟪v i, z⟫ := by
        conv_lhs => lhs; rw [show z = a0 • v0 + ∑ i : Fin m, a i • v i from rfl]
        rw [inner_add_left, inner_smul_left, sum_inner]
        simp only [conj_trivial, inner_smul_left]
      exact h2.symm
    have hnorm : a0 * ‖z‖ ^ 2 + (∑ i : Fin m, a i) * ‖z‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [← add_mul, hsum, one_mul]
    linarith
  linarith

/-- **PCRM Theorem 7 (one-step contraction)** (`convspm`):
Given `r > 1` satisfying the affine error bound `‖x - P_S x‖ ≤ r * max_i dist(x, U_i)`,
the F-SPM operator contracts distance to `S` at every point by
`r_F = √(1 - p_min / r^2) ∈ (0, 1)`. -/
theorem fspmOp_one_step_contraction [FiniteDimensional ℝ E] {m : ℕ} [NeZero m]
    (w : FSPMWeights m) (U : Fin m → AffineSubspace ℝ E)
    (hS_ne : (affInter U : Set E).Nonempty)
    {r : ℝ} (hr1 : 1 < r)
    (heb : ∀ x : E, ‖x - metricProj (affInter U : Set E) x‖ ≤
      r * maxViolation (fun i => (U i : Set E)) x) :
    let rF := Real.sqrt (1 - w.minWeight / r ^ 2)
    0 < rF ∧ rF < 1 ∧
      ∀ x : E, ‖fspmOp w U x - metricProj (affInter U : Set E) x‖ ≤
        rF * ‖x - metricProj (affInter U : Set E) x‖ := by
  have hr_pos : 0 < r := lt_trans zero_lt_one hr1
  have hr2_gt1 : 1 < r ^ 2 := by nlinarith
  have hmin_pos : 0 < w.minWeight := w.minWeight_pos
  have hmin_le1 : w.minWeight ≤ 1 := w.minWeight_le_one
  have hratio_pos : 0 < w.minWeight / r ^ 2 := div_pos hmin_pos (by positivity)
  have hratio_lt1 : w.minWeight / r ^ 2 < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hrad_pos : 0 < 1 - w.minWeight / r ^ 2 := by linarith
  have hrad_lt1 : 1 - w.minWeight / r ^ 2 < 1 := by linarith
  refine ⟨Real.sqrt_pos.mpr hrad_pos, ?_, fun x => ?_⟩
  · calc Real.sqrt (1 - w.minWeight / r ^ 2)
        < Real.sqrt 1 := Real.sqrt_lt_sqrt (le_of_lt hrad_pos) hrad_lt1
      _ = 1 := Real.sqrt_one
  · set sstar := metricProj (affInter U : Set E) x
    have hsstar_mem : sstar ∈ affInter U :=
      metricProj_mem hS_ne (affInter_isClosed U) (affInter_convex U) x
    have hdiff_eq : fspmOp w U x - sstar =
        w.p0 • (x - sstar) + ∑ i : Fin m, w.p i • (metricProj (U i : Set E) x - sstar) := by
      simp only [fspmOp, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
      have h1 : w.p0 • sstar + (∑ i : Fin m, w.p i) • sstar = sstar := by
        rw [← add_smul, w.sum_eq_one, one_smul]
      calc w.p0 • x + ∑ i : Fin m, w.p i • metricProj (U i : Set E) x - sstar
          = w.p0 • x + ∑ i : Fin m, w.p i • metricProj (U i : Set E) x -
              (w.p0 • sstar + (∑ i : Fin m, w.p i) • sstar) := by rw [h1]
        _ = w.p0 • x - w.p0 • sstar +
              (∑ i : Fin m, w.p i • metricProj (U i : Set E) x - (∑ i : Fin m, w.p i) • sstar) := by
            abel
    have hcvx := norm_sq_convex_combo_le w.p0_nonneg (fun i => le_of_lt (w.p_pos i)) w.sum_eq_one
      (x - sstar) (fun i => metricProj (U i : Set E) x - sstar)
    rw [← hdiff_eq] at hcvx
    have hpyth : ∀ i : Fin m, ‖metricProj (U i : Set E) x - sstar‖ ^ 2 =
        ‖x - sstar‖ ^ 2 - ‖x - metricProj (U i : Set E) x‖ ^ 2 := by
      intro i
      have hi_mem : sstar ∈ U i := (mem_affInter_iff U sstar).mp hsstar_mem i
      have hp := metricProj_affine_pythag ⟨sstar, hi_mem⟩ (affineSubspace_isClosed (U i)) x hi_mem
      rw [norm_sub_rev (metricProj (U i : Set E) x) sstar]
      linarith
    have hsum_pyth : w.p0 * ‖x - sstar‖ ^ 2 +
        ∑ i : Fin m, w.p i * ‖metricProj (U i : Set E) x - sstar‖ ^ 2 =
        ‖x - sstar‖ ^ 2 - ∑ i : Fin m, w.p i * ‖x - metricProj (U i : Set E) x‖ ^ 2 := by
      simp only [hpyth, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      have h1 : w.p0 * ‖x - sstar‖ ^ 2 + (∑ i : Fin m, w.p i) * ‖x - sstar‖ ^ 2 =
          ‖x - sstar‖ ^ 2 := by rw [← add_mul, w.sum_eq_one, one_mul]
      linarith
    obtain ⟨i0, hi0⟩ := exists_eq_maxViolation (fun i => (U i : Set E)) x
    have hi0_mem : sstar ∈ U i0 := (mem_affInter_iff U sstar).mp hsstar_mem i0
    have hnorm_i0 : ‖x - metricProj (U i0 : Set E) x‖ = maxViolation (fun i => (U i : Set E)) x := by
      rw [metricProj_norm_eq_infDist ⟨sstar, hi0_mem⟩ (affineSubspace_isClosed (U i0)) (U i0).convex x,
        hi0]
    have hsum_ge : w.minWeight * (maxViolation (fun i => (U i : Set E)) x) ^ 2 ≤
        ∑ i : Fin m, w.p i * ‖x - metricProj (U i : Set E) x‖ ^ 2 := by
      calc w.minWeight * (maxViolation (fun i => (U i : Set E)) x) ^ 2
          = w.minWeight * ‖x - metricProj (U i0 : Set E) x‖ ^ 2 := by rw [hnorm_i0]
        _ ≤ w.p i0 * ‖x - metricProj (U i0 : Set E) x‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (w.minWeight_le i0) (sq_nonneg _)
        _ ≤ ∑ i : Fin m, w.p i * ‖x - metricProj (U i : Set E) x‖ ^ 2 :=
            Finset.single_le_sum (fun i _ => mul_nonneg (le_of_lt (w.p_pos i)) (sq_nonneg _))
              (Finset.mem_univ i0)
    have heb_sq : ‖x - sstar‖ ^ 2 / r ^ 2 ≤ (maxViolation (fun i => (U i : Set E)) x) ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : ‖x - sstar‖ ≤ r * maxViolation (fun i => (U i : Set E)) x := heb x
      have hmv_nn : 0 ≤ maxViolation (fun i => (U i : Set E)) x :=
        maxViolation_nonneg (fun i => (U i : Set E)) x
      have hr_mv_nn : 0 ≤ r * maxViolation (fun i => (U i : Set E)) x :=
        mul_nonneg (le_of_lt hr_pos) hmv_nn
      have h2 : ‖x - sstar‖ ^ 2 ≤ (r * maxViolation (fun i => (U i : Set E)) x) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (x - sstar)]) h1
      have hsq_eq : (r * maxViolation (fun i => (U i : Set E)) x) ^ 2 =
          (maxViolation (fun i => (U i : Set E)) x) ^ 2 * r ^ 2 := by ring
      linarith
    have hdrop : (w.minWeight / r ^ 2) * ‖x - sstar‖ ^ 2 ≤
        ∑ i : Fin m, w.p i * ‖x - metricProj (U i : Set E) x‖ ^ 2 := by
      calc (w.minWeight / r ^ 2) * ‖x - sstar‖ ^ 2
          = w.minWeight * (‖x - sstar‖ ^ 2 / r ^ 2) := by ring
        _ ≤ w.minWeight * (maxViolation (fun i => (U i : Set E)) x) ^ 2 :=
            mul_le_mul_of_nonneg_left heb_sq (le_of_lt hmin_pos)
        _ ≤ ∑ i : Fin m, w.p i * ‖x - metricProj (U i : Set E) x‖ ^ 2 := hsum_ge
    have hsq_le : ‖fspmOp w U x - sstar‖ ^ 2 ≤
        (Real.sqrt (1 - w.minWeight / r ^ 2) * ‖x - sstar‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hrad_pos)]
      linarith
    have hrhs_nn : 0 ≤ Real.sqrt (1 - w.minWeight / r ^ 2) * ‖x - sstar‖ :=
      mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    nlinarith [norm_nonneg (fspmOp w U x - sstar)]

/-- **PCRM Theorem 7 (global linear convergence)** (`convspm`):
For any admissible F-SPM weights `w`, there exists `r_F ∈ (0, 1)` such that for every
starting point `x : E`, the F-SPM sequence `x_k = T_w^[k](x)` satisfies
`‖x_k - P_S(x)‖ ≤ r_F ^ k * ‖x - P_S(x)‖` and converges to `P_S(x)`. -/
theorem fspmOp_linear_convergence [FiniteDimensional ℝ E] {m : ℕ} [NeZero m]
    (w : FSPMWeights m) (U : Fin m → AffineSubspace ℝ E)
    (hS_ne : (affInter U : Set E).Nonempty) :
    ∃ rF : ℝ, 0 < rF ∧ rF < 1 ∧
      (∀ (x : E) (k : ℕ),
        ‖(fspmOp w U)^[k] x - metricProj (affInter U : Set E) x‖ ≤
          rF ^ k * ‖x - metricProj (affInter U : Set E) x‖) ∧
      (∀ x : E, Tendsto (fun k => (fspmOp w U)^[k] x) atTop
        (𝓝 (metricProj (affInter U : Set E) x))) := by
  have hS_ne_inter : (interSet (fun i => (U i : Set E))).Nonempty := by
    rwa [← affInter_coe]
  obtain ⟨r, hr1, heb⟩ := affine_inter_error_bound U hS_ne_inter
  have heb' : ∀ x : E, ‖x - metricProj (affInter U : Set E) x‖ ≤
      r * maxViolation (fun i => (U i : Set E)) x := by
    intro x; rw [affInter_coe]; exact heb x
  obtain ⟨hrF0, hrF1, hone⟩ := fspmOp_one_step_contraction w U hS_ne hr1 heb'
  set rF := Real.sqrt (1 - w.minWeight / r ^ 2)
  have hiter : ∀ (x : E) (k : ℕ),
      ‖(fspmOp w U)^[k] x - metricProj (affInter U : Set E) x‖ ≤
        rF ^ k * ‖x - metricProj (affInter U : Set E) x‖ := by
    intro x k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      have hproj_k : metricProj (affInter U : Set E) ((fspmOp w U)^[k] x) =
          metricProj (affInter U : Set E) x :=
        metricProj_fspmOp_iterate w U hS_ne x k
      calc ‖fspmOp w U ((fspmOp w U)^[k] x) - metricProj (affInter U : Set E) x‖
          = ‖fspmOp w U ((fspmOp w U)^[k] x) -
              metricProj (affInter U : Set E) ((fspmOp w U)^[k] x)‖ := by rw [hproj_k]
        _ ≤ rF * ‖(fspmOp w U)^[k] x -
              metricProj (affInter U : Set E) ((fspmOp w U)^[k] x)‖ := hone _
        _ = rF * ‖(fspmOp w U)^[k] x - metricProj (affInter U : Set E) x‖ := by rw [hproj_k]
        _ ≤ rF * (rF ^ k * ‖x - metricProj (affInter U : Set E) x‖) :=
            mul_le_mul_of_nonneg_left ih (le_of_lt hrF0)
        _ = rF * rF ^ k * ‖x - metricProj (affInter U : Set E) x‖ := by ring
  refine ⟨rF, hrF0, hrF1, hiter, fun x => ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hpow : Tendsto (fun k : ℕ => rF ^ k * ‖x - metricProj (affInter U : Set E) x‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hrF0) hrF1).mul_const
      ‖x - metricProj (affInter U : Set E) x‖
  exact squeeze_zero (fun _ => norm_nonneg _) (hiter x) hpow

/-! ### Optimal Uniform One-Step Contraction Factor (`q_F` in PCRM eq. (4)) -/

/-- Optimal uniform one-step contraction factor of an operator `T` with respect to `S`:
`q(T, S) = sup { ‖T x - P_S x‖ / ‖x - P_S x‖ | x ∉ S }` (and `0` when `S = univ`). -/
noncomputable def contractionFactor (T : E → E) (S : Set E) : ℝ :=
  sSup ((fun x : E => ‖T x - metricProj S x‖ / ‖x - metricProj S x‖) '' Sᶜ)

omit [InnerProductSpace ℝ E] in
lemma contractionFactor_nonneg (T : E → E) (S : Set E) :
    0 ≤ contractionFactor T S := by
  by_cases hne : (Sᶜ : Set E).Nonempty
  · exact Real.sSup_nonneg (by rintro _ ⟨x, _, rfl⟩; positivity)
  · have hemp : ((fun x : E => ‖T x - metricProj S x‖ / ‖x - metricProj S x‖) '' Sᶜ) = ∅ := by
      simp [Set.not_nonempty_iff_eq_empty.mp hne]
    simp [contractionFactor, hemp]

omit [InnerProductSpace ℝ E] in
lemma contractionFactor_le_of_bound {T : E → E} {S : Set E} {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ x : E, ‖T x - metricProj S x‖ ≤ c * ‖x - metricProj S x‖) :
    contractionFactor T S ≤ c := by
  apply Real.sSup_le _ hc
  rintro _ ⟨x, _, rfl⟩
  dsimp only
  by_cases h0 : ‖x - metricProj S x‖ = 0
  · rw [h0, div_zero]; exact hc
  · have hpos : 0 < ‖x - metricProj S x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    exact (div_le_iff₀ hpos).mpr (hbound x)

omit [InnerProductSpace ℝ E] in
lemma contractionFactor_mono {T₁ T₂ : E → E} {S : Set E} {c : ℝ} (hc : 0 ≤ c)
    (hbound₂ : ∀ x : E, ‖T₂ x - metricProj S x‖ ≤ c * ‖x - metricProj S x‖)
    (hle : ∀ x : E, ‖T₁ x - metricProj S x‖ ≤ ‖T₂ x - metricProj S x‖) :
    contractionFactor T₁ S ≤ contractionFactor T₂ S := by
  by_cases hne : (Sᶜ : Set E).Nonempty
  · have hbdd₂ : BddAbove ((fun x : E => ‖T₂ x - metricProj S x‖ / ‖x - metricProj S x‖) '' Sᶜ) := by
      refine ⟨c, ?_⟩
      rintro _ ⟨x, _, rfl⟩
      dsimp only
      by_cases h0 : ‖x - metricProj S x‖ = 0
      · rw [h0, div_zero]; exact hc
      · exact (div_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))).mpr (hbound₂ x)
    apply csSup_le (hne.image _)
    rintro _ ⟨x, hx, rfl⟩
    calc ‖T₁ x - metricProj S x‖ / ‖x - metricProj S x‖
        ≤ ‖T₂ x - metricProj S x‖ / ‖x - metricProj S x‖ :=
          div_le_div_of_nonneg_right (hle x) (norm_nonneg _)
      _ ≤ contractionFactor T₂ S := le_csSup hbdd₂ ⟨x, hx, rfl⟩
  · have hemp : Sᶜ = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    simp [contractionFactor, hemp]

/-- Every admissible F-SPM operator has optimal contraction factor `q_F(w) < 1`. -/
theorem contractionFactor_fspmOp_lt_one [FiniteDimensional ℝ E] {m : ℕ} [NeZero m]
    (w : FSPMWeights m) (U : Fin m → AffineSubspace ℝ E)
    (hS_ne : (affInter U : Set E).Nonempty) :
    contractionFactor (fspmOp w U) (affInter U : Set E) < 1 := by
  have hS_ne_inter : (interSet (fun i => (U i : Set E))).Nonempty := by rwa [← affInter_coe]
  obtain ⟨r, hr1, heb⟩ := affine_inter_error_bound U hS_ne_inter
  have heb' : ∀ x : E, ‖x - metricProj (affInter U : Set E) x‖ ≤
      r * maxViolation (fun i => (U i : Set E)) x := fun x => by rw [affInter_coe]; exact heb x
  obtain ⟨hrF0, hrF1, hone⟩ := fspmOp_one_step_contraction w U hS_ne hr1 heb'
  exact lt_of_le_of_lt (contractionFactor_le_of_bound (le_of_lt hrF0) hone) hrF1

end FSPM

end PCRM
