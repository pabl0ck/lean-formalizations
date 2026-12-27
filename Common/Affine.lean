import Common.Projections
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.AffineSpace.Combination
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Convex.Basic

/-!
# Affine Subspaces, Affine Projections, Reflections, and Affine Error Bounds (`Common.Affine`)

This module formalizes the geometric properties of projections and reflections onto affine
subspaces in a real Hilbert space `E`, used directly in `PCRM` (and compatible with `Halpern`
and `ecCRM`):

* Every affine subspace in a finite-dimensional real inner product space is closed and convex.
* **PCRM Proposition 2** (`metricProj_affine_inner_eq_zero`, `metricProj_affine_pythag`,
  `reflector_affine_norm_sub_eq`, `metricProj_affine_combo`, `reflector_affine_combo`):
  orthogonality characterization, exact Pythagoras, reflection isometry, and affineness of
  `P_A` and `R_A`.
* **PCRM Lemma 3** (`metricProj_inter_of_affine`):
  `P_{U ∩ V}(P_U x) = P_{U ∩ V}(R_U x) = P_{U ∩ V}(x)` for affine subspaces `U, V`.
* **PCRM Proposition 4** (`affine_inter_error_bound`):
  self-contained proof from first principles (via compactness on the unit sphere in `Vᗮ`)
  that any finite collection of affine subspaces `U_1, …, U_m` with nonempty intersection `S`
  in a finite-dimensional real inner product space satisfies a global linear error bound
  `‖x - P_S x‖ ≤ r_m * max_i dist(x, U_i)` with `r_m > 1`.
-/

open Set Metric Filter Topology BigOperators Finset
open scoped RealInnerProductSpace Classical

namespace Common

section AffineProj

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every affine subspace of a finite-dimensional real inner product space is closed. -/
lemma affineSubspace_isClosed [FiniteDimensional ℝ E] (A : AffineSubspace ℝ E) :
    IsClosed (A : Set E) := by
  by_cases hne : (A : Set E).Nonempty
  · obtain ⟨a₀, ha₀⟩ := hne
    have heq : (A : Set E) = (fun x : E => x - a₀) ⁻¹' (A.direction : Set E) := by
      ext x
      simp only [Set.mem_preimage, SetLike.mem_coe]
      constructor
      · intro hx
        simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hx ha₀
      · intro hx
        have hmem : (x - a₀) +ᵥ a₀ ∈ A := AffineSubspace.vadd_mem_of_mem_direction hx ha₀
        simpa [vadd_eq_add] using hmem
    rw [heq]
    exact (Submodule.isClosed_of_finiteDimensional A.direction).preimage
      (continuous_id.sub continuous_const)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact isClosed_empty

/-- Every affine subspace is convex. -/
lemma affineSubspace_convex (A : AffineSubspace ℝ E) : Convex ℝ (A : Set E) :=
  A.convex

/-- Helper: reflection of `s ∈ A` through `x̄ ∈ A` (`2 • x̄ - s`) remains in `A`. -/
lemma affineSubspace_symm_mem {A : AffineSubspace ℝ E} {xbar s : E}
    (hx : xbar ∈ A) (hs : s ∈ A) : (2 : ℝ) • xbar - s ∈ A := by
  have hdir : xbar - s ∈ A.direction := by
    simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hx hs
  have hmem : (xbar - s) +ᵥ xbar ∈ A := AffineSubspace.vadd_mem_of_mem_direction hdir hx
  have heq : (xbar - s) +ᵥ xbar = (2 : ℝ) • xbar - s := by
    rw [vadd_eq_add, two_smul]; abel
  rwa [heq] at hmem

/-- **PCRM Proposition 2 (i)**: For a closed nonempty affine subspace `A` and `x̄ ∈ A`,
`x̄ = P_A(x)` if and only if `⟪x - x̄, s - x̄⟫ = 0` for all `s ∈ A`. -/
theorem metricProj_affine_inner_eq_zero_iff [CompleteSpace E] {A : AffineSubspace ℝ E}
    (hA_ne : (A : Set E).Nonempty) (hA_cl : IsClosed (A : Set E))
    {x xbar : E} (hxbar : xbar ∈ A) :
    xbar = metricProj (A : Set E) x ↔ ∀ s ∈ A, ⟪x - xbar, s - xbar⟫ = 0 := by
  constructor
  · rintro rfl s hs
    have hle1 : ⟪x - metricProj (A : Set E) x, s - metricProj (A : Set E) x⟫ ≤ 0 :=
      metricProj_inner_le_zero hA_ne hA_cl A.convex x s hs
    have hsym : (2 : ℝ) • metricProj (A : Set E) x - s ∈ A :=
      affineSubspace_symm_mem (metricProj_mem hA_ne hA_cl A.convex x) hs
    have hle2 : ⟪x - metricProj (A : Set E) x,
        ((2 : ℝ) • metricProj (A : Set E) x - s) - metricProj (A : Set E) x⟫ ≤ 0 :=
      metricProj_inner_le_zero hA_ne hA_cl A.convex x _ hsym
    have hneg : ((2 : ℝ) • metricProj (A : Set E) x - s) - metricProj (A : Set E) x =
        -(s - metricProj (A : Set E) x) := by rw [two_smul]; abel
    rw [hneg, inner_neg_right] at hle2
    linarith
  · intro horth
    exact (eq_metricProj_of_inner_le_zero hA_ne hA_cl A.convex hxbar
      (fun w hw => le_of_eq (horth w hw))).symm

lemma metricProj_affine_inner_eq_zero [CompleteSpace E] {A : AffineSubspace ℝ E}
    (hA_ne : (A : Set E).Nonempty) (hA_cl : IsClosed (A : Set E))
    (x : E) {s : E} (hs : s ∈ A) :
    ⟪x - metricProj (A : Set E) x, s - metricProj (A : Set E) x⟫ = 0 :=
  (metricProj_affine_inner_eq_zero_iff hA_ne hA_cl
    (metricProj_mem hA_ne hA_cl A.convex x)).mp rfl s hs

/-- Orthogonality of `x - P_A(x)` to every direction vector `v ∈ A.direction`. -/
lemma metricProj_affine_inner_direction [CompleteSpace E] {A : AffineSubspace ℝ E}
    (hA_ne : (A : Set E).Nonempty) (hA_cl : IsClosed (A : Set E))
    (x : E) {v : E} (hv : v ∈ A.direction) :
    ⟪x - metricProj (A : Set E) x, v⟫ = 0 := by
  set p := metricProj (A : Set E) x
  have hp : p ∈ A := metricProj_mem hA_ne hA_cl A.convex x
  have hmem : v +ᵥ p ∈ A := AffineSubspace.vadd_mem_of_mem_direction hv hp
  have horth := metricProj_affine_inner_eq_zero hA_ne hA_cl x hmem
  have heq : (v +ᵥ p) - p = v := by rw [vadd_eq_add]; abel
  rwa [heq] at horth

/-- **PCRM Proposition 2 (ii)**: Exact Pythagorean identity for affine projection:
`‖x - P_A(x)‖^2 = ‖x - s‖^2 - ‖s - P_A(x)‖^2` for all `s ∈ A`. -/
theorem metricProj_affine_pythag [CompleteSpace E] {A : AffineSubspace ℝ E}
    (hA_ne : (A : Set E).Nonempty) (hA_cl : IsClosed (A : Set E))
    (x : E) {s : E} (hs : s ∈ A) :
    ‖x - metricProj (A : Set E) x‖ ^ 2 = ‖x - s‖ ^ 2 - ‖s - metricProj (A : Set E) x‖ ^ 2 := by
  set p := metricProj (A : Set E) x
  have horth : ⟪x - p, s - p⟫ = 0 := metricProj_affine_inner_eq_zero hA_ne hA_cl x hs
  have heq : x - s = (x - p) - (s - p) := by abel
  have hsq : ‖x - s‖ ^ 2 = ‖x - p‖ ^ 2 - 2 * ⟪x - p, s - p⟫ + ‖s - p‖ ^ 2 := by
    rw [heq, norm_sub_sq_real]
  linarith

/-- **PCRM Proposition 2 (iii)**: Reflection through an affine subspace `A` preserves
distances to every `s ∈ A`: `‖x - s‖ = ‖R_A(x) - s‖`. -/
theorem reflector_affine_norm_sub_eq [CompleteSpace E] {A : AffineSubspace ℝ E}
    (hA_ne : (A : Set E).Nonempty) (hA_cl : IsClosed (A : Set E))
    (x : E) {s : E} (hs : s ∈ A) :
    ‖x - s‖ = ‖reflector (A : Set E) x - s‖ := by
  set p := metricProj (A : Set E) x
  have horth : ⟪x - p, s - p⟫ = 0 := metricProj_affine_inner_eq_zero hA_ne hA_cl x hs
  have h1 : x - s = (x - p) - (s - p) := by abel
  have h2 : reflector (A : Set E) x - s = -(x - p) - (s - p) := by
    simp only [reflector, p, two_smul]; abel
  have hsq1 : ‖x - s‖ ^ 2 = ‖x - p‖ ^ 2 + ‖s - p‖ ^ 2 := by
    rw [h1, norm_sub_sq_real, horth]; ring
  have hsq2 : ‖reflector (A : Set E) x - s‖ ^ 2 = ‖x - p‖ ^ 2 + ‖s - p‖ ^ 2 := by
    rw [h2, norm_sub_sq_real, inner_neg_left, norm_neg, horth]; ring
  nlinarith [norm_nonneg (x - s), norm_nonneg (reflector (A : Set E) x - s)]

/-- Any finite affine combination of points in an affine subspace `A` belongs to `A`. -/
lemma affineSubspace_sum_mem {ι : Type*} {A : AffineSubspace ℝ E} {I : Finset ι}
    {w : ι → ℝ} {y : ι → E} (hy : ∀ i ∈ I, y i ∈ A) (hw : ∑ i ∈ I, w i = 1) :
    ∑ i ∈ I, w i • y i ∈ A := by
  have hne : I.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hw
  obtain ⟨i₀, hi₀⟩ := hne
  have hdir : ∑ i ∈ I, w i • (y i - y i₀) ∈ A.direction :=
    Submodule.sum_mem _ fun i hi =>
      Submodule.smul_mem _ (w i) (by
        simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction (hy i hi) (hy i₀ hi₀))
  have hmem : (∑ i ∈ I, w i • (y i - y i₀)) +ᵥ y i₀ ∈ A :=
    AffineSubspace.vadd_mem_of_mem_direction hdir (hy i₀ hi₀)
  have heq : (∑ i ∈ I, w i • (y i - y i₀)) +ᵥ y i₀ = ∑ i ∈ I, w i • y i := by
    simp only [vadd_eq_add, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw, one_smul]
    abel
  rwa [heq] at hmem

/-- **PCRM Proposition 2 (iv)** (for `P_A`): Projection onto a closed nonempty affine subspace `A`
preserves arbitrary finite affine combinations. -/
theorem metricProj_affine_combo [CompleteSpace E] {ι : Type*} {A : AffineSubspace ℝ E}
    (hA_ne : (A : Set E).Nonempty) (hA_cl : IsClosed (A : Set E))
    {I : Finset ι} {w : ι → ℝ} {y : ι → E} (hw : ∑ i ∈ I, w i = 1) :
    metricProj (A : Set E) (∑ i ∈ I, w i • y i) =
      ∑ i ∈ I, w i • metricProj (A : Set E) (y i) := by
  set p := fun i => metricProj (A : Set E) (y i)
  have hp_mem : ∀ i ∈ I, p i ∈ A := fun i _ => metricProj_mem hA_ne hA_cl A.convex (y i)
  have hcomb_mem : ∑ i ∈ I, w i • p i ∈ A := affineSubspace_sum_mem hp_mem hw
  symm
  rw [metricProj_affine_inner_eq_zero_iff hA_ne hA_cl hcomb_mem]
  intro s hs
  have hdir : s - ∑ i ∈ I, w i • p i ∈ A.direction := by
    simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hs hcomb_mem
  have hdiff : (∑ i ∈ I, w i • y i) - ∑ i ∈ I, w i • p i =
      ∑ i ∈ I, w i • (y i - p i) := by
    simp only [smul_sub, Finset.sum_sub_distrib]
  rw [hdiff, sum_inner]
  apply Finset.sum_eq_zero
  intro i _
  rw [inner_smul_left]
  simp only [conj_trivial]
  rw [metricProj_affine_inner_direction hA_ne hA_cl (y i) hdir, mul_zero]

/-- **PCRM Proposition 2 (iv)** (for `R_A`): Reflection through a closed nonempty affine subspace `A`
preserves arbitrary finite affine combinations. -/
theorem reflector_affine_combo [CompleteSpace E] {ι : Type*} {A : AffineSubspace ℝ E}
    (hA_ne : (A : Set E).Nonempty) (hA_cl : IsClosed (A : Set E))
    {I : Finset ι} {w : ι → ℝ} {y : ι → E} (hw : ∑ i ∈ I, w i = 1) :
    reflector (A : Set E) (∑ i ∈ I, w i • y i) =
      ∑ i ∈ I, w i • reflector (A : Set E) (y i) := by
  simp only [reflector, metricProj_affine_combo hA_ne hA_cl hw, Finset.smul_sum, smul_sub,
    Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_comm]

/-- Specialization of affineness to `2 • y - x`: `P_A(2 • y - x) = 2 • P_A(y) - P_A(x)`. -/
lemma metricProj_affine_two_sub [CompleteSpace E] {A : AffineSubspace ℝ E}
    (hA_ne : (A : Set E).Nonempty) (hA_cl : IsClosed (A : Set E)) (y x : E) :
    metricProj (A : Set E) ((2 : ℝ) • y - x) =
      (2 : ℝ) • metricProj (A : Set E) y - metricProj (A : Set E) x := by
  have h := metricProj_affine_combo hA_ne hA_cl (I := (Finset.univ : Finset (Fin 2)))
    (w := ![2, -1]) (y := ![y, x]) (by simp [Fin.sum_univ_two]; norm_num)
  simpa [Fin.sum_univ_two, sub_eq_add_neg] using h

/-- If every generator `f i` projects to the same point `s⋆ ∈ A`, then every point in
`affineSpan ℝ (Set.range f)` also projects to `s⋆`. -/
lemma metricProj_affine_of_mem_affineSpan [CompleteSpace E] {ι : Type*} {A : AffineSubspace ℝ E}
    (hA_ne : (A : Set E).Nonempty) (hA_cl : IsClosed (A : Set E))
    {f : ι → E} {sstar : E} (hf : ∀ i, metricProj (A : Set E) (f i) = sstar)
    {w : E} (hw : w ∈ affineSpan ℝ (Set.range f)) :
    metricProj (A : Set E) w = sstar := by
  rw [mem_affineSpan_iff_eq_affineCombination] at hw
  obtain ⟨s, g, hg, rfl⟩ := hw
  have hcomb_eq : s.affineCombination ℝ f g = ∑ i ∈ s, g i • f i := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hg]
  rw [hcomb_eq, metricProj_affine_combo hA_ne hA_cl hg]
  calc ∑ i ∈ s, g i • metricProj (A : Set E) (f i)
      = ∑ i ∈ s, g i • sstar := Finset.sum_congr rfl (fun i _ => by rw [hf i])
    _ = (∑ i ∈ s, g i) • sstar := (Finset.sum_smul ..).symm
    _ = sstar := by rw [hg, one_smul]

/-- **PCRM Lemma 3** (`lemafflem1`):
For closed affine subspaces `U, V` with nonempty intersection `U ∩ V`,
`P_{U ∩ V}(P_U x) = P_{U ∩ V}(x)` and `P_{U ∩ V}(R_U x) = P_{U ∩ V}(x)`. -/
theorem metricProj_inter_of_affine [CompleteSpace E] {U V : AffineSubspace ℝ E}
    (hU_cl : IsClosed (U : Set E)) (hV_cl : IsClosed (V : Set E))
    (hUV_ne : ((U ⊓ V : AffineSubspace ℝ E) : Set E).Nonempty) (x : E) :
    metricProj ((U ⊓ V : AffineSubspace ℝ E) : Set E) (metricProj (U : Set E) x) =
      metricProj ((U ⊓ V : AffineSubspace ℝ E) : Set E) x ∧
    metricProj ((U ⊓ V : AffineSubspace ℝ E) : Set E) (reflector (U : Set E) x) =
      metricProj ((U ⊓ V : AffineSubspace ℝ E) : Set E) x := by
  have hUV_coe : ((U ⊓ V : AffineSubspace ℝ E) : Set E) = (U : Set E) ∩ (V : Set E) := rfl
  have hUV_cl : IsClosed ((U ⊓ V : AffineSubspace ℝ E) : Set E) := by
    rw [hUV_coe]; exact hU_cl.inter hV_cl
  have hU_ne : (U : Set E).Nonempty := by
    obtain ⟨p, hp⟩ := hUV_ne
    exact ⟨p, hp.1⟩
  have hP : metricProj ((U ⊓ V : AffineSubspace ℝ E) : Set E) (metricProj (U : Set E) x) =
      metricProj ((U ⊓ V : AffineSubspace ℝ E) : Set E) x := by
    set q := metricProj ((U ⊓ V : AffineSubspace ℝ E) : Set E) (metricProj (U : Set E) x)
    have hq_mem : q ∈ (U ⊓ V : AffineSubspace ℝ E) :=
      metricProj_mem hUV_ne hUV_cl (U ⊓ V).convex (metricProj (U : Set E) x)
    have hq_U : q ∈ U := hq_mem.1
    rw [metricProj_affine_inner_eq_zero_iff hUV_ne hUV_cl hq_mem]
    intro s hs
    have hs_U : s ∈ U := hs.1
    -- eq (1) & (2): ⟪x - P_U x, q - P_U x⟫ = 0 and ⟪x - P_U x, s - P_U x⟫ = 0
    have h1 : ⟪x - metricProj (U : Set E) x, q - metricProj (U : Set E) x⟫ = 0 :=
      metricProj_affine_inner_eq_zero hU_ne hU_cl x hq_U
    have h2 : ⟪x - metricProj (U : Set E) x, s - metricProj (U : Set E) x⟫ = 0 :=
      metricProj_affine_inner_eq_zero hU_ne hU_cl x hs_U
    have h3 : ⟪x - metricProj (U : Set E) x, s - q⟫ = 0 := by
      have heq : s - q = (s - metricProj (U : Set E) x) - (q - metricProj (U : Set E) x) := by abel
      rw [heq, inner_sub_right, h2, h1, sub_self]
    have h4 : ⟪metricProj (U : Set E) x - q, s - q⟫ = 0 :=
      metricProj_affine_inner_eq_zero hUV_ne hUV_cl (metricProj (U : Set E) x) hs
    have heq : x - q = (x - metricProj (U : Set E) x) + (metricProj (U : Set E) x - q) := by abel
    rw [heq, inner_add_left, h3, h4, add_zero]
  refine ⟨hP, ?_⟩
  simp only [reflector]
  rw [metricProj_affine_two_sub hUV_ne hUV_cl, hP, two_smul]
  abel

/-- **PCRM Proposition 4** (`inducdist`, global linear error bound for affine subspaces):
For finitely many affine subspaces `U_1, …, U_m` in a finite-dimensional real inner product
space with nonempty intersection `S = ⋂_i U_i`, there exists `r > 1` such that
`‖x - P_S(x)‖ ≤ r * max_i dist(x, U_i)` for every `x : E`. -/
theorem affine_inter_error_bound [FiniteDimensional ℝ E] {m : ℕ} [NeZero m]
    (U : Fin m → AffineSubspace ℝ E)
    (hS_ne : (interSet (fun i => (U i : Set E))).Nonempty) :
    ∃ r > (1 : ℝ), ∀ x : E,
      ‖x - metricProj (interSet (fun i => (U i : Set E))) x‖ ≤
        r * maxViolation (fun i => (U i : Set E)) x := by
  set Uset : Fin m → Set E := fun i => (U i : Set E)
  set S_aff : AffineSubspace ℝ E := ⨅ i : Fin m, U i
  have hmem_S_iff : ∀ x : E, x ∈ S_aff ↔ ∀ i : Fin m, x ∈ U i := by
    intro x
    constructor
    · intro hx i
      exact iInf_le U i hx
    · intro hx
      have hle : AffineSubspace.mk' x ⊥ ≤ S_aff := by
        refine le_iInf (fun i => ?_)
        intro y hy
        rw [AffineSubspace.mem_mk'] at hy
        have hyx : y = x := sub_eq_zero.mp (by simpa [vsub_eq_sub] using hy)
        rw [hyx]
        exact hx i
      exact hle (AffineSubspace.self_mem_mk' x ⊥)
  have hS_eq : (S_aff : Set E) = interSet Uset := by
    ext x
    simp only [SetLike.mem_coe, interSet, Set.mem_iInter, Uset]
    exact hmem_S_iff x
  have hS_cl : IsClosed (S_aff : Set E) := affineSubspace_isClosed S_aff
  have hS_ne' : (S_aff : Set E).Nonempty := by rwa [hS_eq]
  have ⟨s₀, hs₀⟩ := hS_ne'
  -- Direction subspaces V_i = (U i).direction and V = S_aff.direction = ⨅ i, V_i
  set V : Submodule ℝ E := S_aff.direction
  have hV_eq : (V : Set E) = ⋂ i : Fin m, ((U i).direction : Set E) := by
    ext v
    simp only [V, SetLike.mem_coe, Set.mem_iInter]
    constructor
    · intro hv i
      have hmem : v +ᵥ s₀ ∈ S_aff := AffineSubspace.vadd_mem_of_mem_direction hv hs₀
      have hmem_i : v +ᵥ s₀ ∈ U i := (hmem_S_iff _).mp hmem i
      have hs₀_i : s₀ ∈ U i := (hmem_S_iff _).mp hs₀ i
      simpa [vsub_vadd] using AffineSubspace.vsub_mem_direction hmem_i hs₀_i
    · intro hv
      have hmem : v +ᵥ s₀ ∈ S_aff := (hmem_S_iff _).mpr fun i =>
        AffineSubspace.vadd_mem_of_mem_direction (hv i) ((hmem_S_iff _).mp hs₀ i)
      simpa [vsub_vadd] using AffineSubspace.vsub_mem_direction hmem hs₀
  -- Define continuous positively homogeneous function f(u) = max_i dist(u, V_i)
  let Vset : Fin m → Set E := fun i => ((U i).direction : Set E)
  let f : E → ℝ := maxViolation Vset
  have hf_cont : Continuous f := continuous_maxViolation Vset
  have hf_smul : ∀ (t : ℝ), 0 < t → ∀ u : E, f (t • u) = t * f u := by
    intro t ht u
    have h1 : ∀ i : Fin m, Metric.infDist (t • u) (Vset i) = t * Metric.infDist u (Vset i) := by
      intro i
      have hVi_ne : (Vset i).Nonempty := ⟨0, (U i).direction.zero_mem⟩
      have hVi_cl : IsClosed (Vset i) := Submodule.isClosed_of_finiteDimensional (U i).direction
      have hVi_cvx : Convex ℝ (Vset i) := (U i).direction.convex
      rw [← metricProj_norm_eq_infDist hVi_ne hVi_cl hVi_cvx,
        ← metricProj_norm_eq_infDist hVi_ne hVi_cl hVi_cvx]
      have hproj_smul : metricProj (Vset i) (t • u) = t • metricProj (Vset i) u := by
        apply eq_metricProj_of_inner_le_zero hVi_ne hVi_cl hVi_cvx
          ((U i).direction.smul_mem t (metricProj_mem hVi_ne hVi_cl hVi_cvx u))
        intro w hw
        have hw' : t⁻¹ • w ∈ Vset i := (U i).direction.smul_mem t⁻¹ hw
        have hstep := metricProj_inner_le_zero hVi_ne hVi_cl hVi_cvx u (t⁻¹ • w) hw'
        have heq1 : t • u - t • metricProj (Vset i) u = t • (u - metricProj (Vset i) u) := by
          rw [smul_sub]
        have heq2 : w - t • metricProj (Vset i) u = t • (t⁻¹ • w - metricProj (Vset i) u) := by
          rw [smul_sub, smul_smul, mul_inv_cancel₀ (ne_of_gt ht), one_smul]
        rw [heq1, heq2, inner_smul_left, inner_smul_right]
        simp only [conj_trivial]
        exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht)
          (mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht) hstep)
      rw [hproj_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg (le_of_lt ht)]
    apply le_antisymm
    · rw [maxViolation_le_iff]
      intro i
      rw [h1 i]
      exact mul_le_mul_of_nonneg_left (infDist_le_maxViolation Vset u i) (le_of_lt ht)
    · obtain ⟨i, hi⟩ := exists_eq_maxViolation Vset u
      dsimp only [f]
      rw [← hi, ← h1 i]
      exact infDist_le_maxViolation Vset (t • u) i
  -- Relate dist(x, U_i) to f(x - P_S x):
  have hdist_eq : ∀ x : E,
      maxViolation Uset x = f (x - metricProj (S_aff : Set E) x) := by
    intro x
    set p := metricProj (S_aff : Set E) x
    have hp : p ∈ S_aff := metricProj_mem hS_ne' hS_cl S_aff.convex x
    have hcomp : ∀ i : Fin m, Metric.infDist x (Uset i) = Metric.infDist (x - p) (Vset i) := by
      intro i
      have hpi : p ∈ U i := (hmem_S_iff p).mp hp i
      have hUi_eq : Uset i = (fun v : E => v + p) '' Vset i := by
        ext y
        simp only [Uset, Vset, Set.mem_image, SetLike.mem_coe]
        constructor
        · intro hy
          refine ⟨y - p, ?_, sub_add_cancel y p⟩
          simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hy hpi
        · rintro ⟨v, hv, rfl⟩
          simpa [vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction hv hpi
      rw [Metric.infDist_eq_iInf, Metric.infDist_eq_iInf]
      have : Nonempty (Uset i) := ⟨⟨p, hpi⟩⟩
      have : Nonempty (Vset i) := ⟨⟨0, (U i).direction.zero_mem⟩⟩
      apply le_antisymm
      · apply le_ciInf
        intro v
        have hmem : (v : E) + p ∈ Uset i := by
          rw [hUi_eq]; exact ⟨v, v.2, rfl⟩
        calc ⨅ w : Uset i, dist x w
            ≤ dist x ((v : E) + p) :=
              ciInf_le ⟨0, Set.forall_mem_range.mpr (fun _ => dist_nonneg)⟩ (⟨(v : E) + p, hmem⟩ : Uset i)
          _ = dist (x - p) v := by rw [dist_eq_norm, dist_eq_norm]; congr 1; abel
      · apply le_ciInf
        intro w
        have hmem : (w : E) - p ∈ Vset i := by
          simpa [Vset, vsub_eq_sub] using AffineSubspace.vsub_mem_direction w.2 hpi
        calc ⨅ v : Vset i, dist (x - p) v
            ≤ dist (x - p) ((w : E) - p) :=
              ciInf_le ⟨0, Set.forall_mem_range.mpr (fun _ => dist_nonneg)⟩ (⟨(w : E) - p, hmem⟩ : Vset i)
          _ = dist x w := by rw [dist_eq_norm, dist_eq_norm]; congr 1; abel
    apply le_antisymm
    · rw [maxViolation_le_iff]
      intro i; rw [hcomp i]; exact infDist_le_maxViolation Vset _ i
    · rw [maxViolation_le_iff]
      intro i; rw [← hcomp i]; exact infDist_le_maxViolation Uset _ i
  -- Compact unit sphere K = {u ∈ Vᗮ | ‖u‖ = 1}
  set K : Set E := (Vᗮ : Set E) ∩ Metric.sphere 0 1
  have hK_comp : IsCompact K := by
    have hVperp_cl : IsClosed (Vᗮ : Set E) := Submodule.isClosed_of_finiteDimensional Vᗮ
    exact (isCompact_sphere (0 : E) 1).inter_left hVperp_cl
  by_cases hK_ne : K.Nonempty
  · obtain ⟨u₀, hu₀K, hu₀_min⟩ := hK_comp.exists_isMinOn hK_ne hf_cont.continuousOn
    have hu₀_norm : ‖u₀‖ = 1 := by simpa [Metric.mem_sphere] using hu₀K.2
    have hμ_pos : 0 < f u₀ := by
      have hnn : 0 ≤ f u₀ := maxViolation_nonneg Vset u₀
      by_contra hle
      have hf0 : f u₀ = 0 := le_antisymm (not_lt.mp hle) hnn
      have hu₀_V : u₀ ∈ V := by
        have hmem_inter : u₀ ∈ interSet Vset :=
          (maxViolation_eq_zero_iff (fun i => ⟨0, (U i).direction.zero_mem⟩)
            (fun i => Submodule.isClosed_of_finiteDimensional (U i).direction) u₀).mp hf0
        show u₀ ∈ (V : Set E)
        rw [hV_eq]; exact hmem_inter
      have horth : ⟪u₀, u₀⟫ = 0 := Submodule.inner_right_of_mem_orthogonal hu₀_V hu₀K.1
      rw [real_inner_self_eq_norm_sq, hu₀_norm] at horth
      norm_num at horth
    refine ⟨max 2 (1 / f u₀), lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun x => ?_⟩
    rw [← hS_eq, hdist_eq x]
    set u := x - metricProj (S_aff : Set E) x
    by_cases hu0 : u = 0
    · rw [hu0, norm_zero]
      exact mul_nonneg (le_trans zero_le_two (le_max_left _ _)) (maxViolation_nonneg Vset 0)
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      have hu_perp : u ∈ Vᗮ := by
        rw [Submodule.mem_orthogonal]
        intro v hv
        rw [real_inner_comm]
        exact metricProj_affine_inner_direction hS_ne' hS_cl x hv
      have hunit_mem : (‖u‖⁻¹ • u) ∈ K := by
        refine ⟨Vᗮ.smul_mem ‖u‖⁻¹ hu_perp, ?_⟩
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hu_pos)),
          inv_mul_cancel₀ (ne_of_gt hu_pos)]
      have hmin : f u₀ ≤ f (‖u‖⁻¹ • u) := hu₀_min hunit_mem
      rw [hf_smul ‖u‖⁻¹ (inv_pos.mpr hu_pos) u] at hmin
      have hle1 : ‖u‖ ≤ (1 / f u₀) * f u := by
        have h1 : f u₀ * ‖u‖ ≤ f u := by
          have := mul_le_mul_of_nonneg_right hmin (le_of_lt hu_pos)
          rwa [mul_comm (‖u‖⁻¹) (f u), mul_assoc, inv_mul_cancel₀ (ne_of_gt hu_pos), mul_one] at this
        rw [one_div_mul_eq_div, le_div_iff₀ hμ_pos]
        linarith
      exact le_trans hle1 (mul_le_mul_of_nonneg_right (le_max_right _ _) (maxViolation_nonneg Vset u))
  · -- K is empty, so Vᗮ = ⊥, hence x - P_S x = 0 for all x!
    refine ⟨2, by norm_num, fun x => ?_⟩
    rw [← hS_eq]
    set u := x - metricProj (S_aff : Set E) x
    have hu0 : u = 0 := by
      by_contra hne
      have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hne
      have hu_perp : u ∈ Vᗮ := by
        rw [Submodule.mem_orthogonal]
        intro v hv
        rw [real_inner_comm]
        exact metricProj_affine_inner_direction hS_ne' hS_cl x hv
      have hmem : (‖u‖⁻¹ • u) ∈ K := by
        refine ⟨Vᗮ.smul_mem ‖u‖⁻¹ hu_perp, ?_⟩
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hu_pos)),
          inv_mul_cancel₀ (ne_of_gt hu_pos)]
      exact hK_ne ⟨_, hmem⟩
    rw [hu0, norm_zero]
    exact mul_nonneg zero_le_two (maxViolation_nonneg Uset x)

end AffineProj

end Common
