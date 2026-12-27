import Halpern.Projections
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Preliminaries (Section 2 of Barros et al.)

This module formalizes the geometric definitions and preliminary lemmas of Section 2:

* Equation (2.1): intersection `interSet U`, distance to the intersection `distToInter U z`
  (`𝔇(z)`), and maximal constraint violation `maxViolation U z` (`δ(z)`).
* **Lemma 2.1** (`tendsto_distToInter_of_bounded_of_maxViolation`): if `(z_k)` is bounded
  and `δ(z_k) → 0`, then `𝔇(z_k) → 0`.
* **Assumption 2.3** (`LocalDecrease` and `LocalDecreaseOn`, cf. Remark 2.4):
  `‖T x - s‖^2 ≤ ‖x - s‖^2 - c₀ * δ(x)^2`.
* **Definition 2.5** & **Lemma 2.6** (`fixedPoints_eq_interSet`): `Fix(T) = S`.
* **Definition 2.7** (`HolderRegular`, `HolderErrorBoundOn`): `γ`-Hölder regularity.
* **Lemma 2.8** (`holder_eb_contraction`): Hölder-EB induced contraction
  `𝔇(T x) ≤ 𝔇(x) * (1 - τ * 𝔇(x)^λ)`.
-/

open Set Filter Metric Topology
open scoped RealInnerProductSpace

namespace Halpern

section InterAndViolation

variable {E : Type*} [NormedAddCommGroup E]
variable {m : ℕ}

/-- The intersection `S = ⋂_{i=1}^m U_i`. -/
def interSet (U : Fin m → Set E) : Set E :=
  ⋂ i, U i

/-- Distance to the intersection `𝔇(z) = dist(z, S)`. -/
noncomputable def distToInter (U : Fin m → Set E) (z : E) : ℝ :=
  Metric.infDist z (interSet U)

/-- Maximal constraint violation `δ(z) = max_{1 ≤ i ≤ m} dist(z, U_i)`.
When `m = 0`, defaults to `0`. -/
noncomputable def maxViolation (U : Fin m → Set E) (z : E) : ℝ :=
  if h : (Finset.univ : Finset (Fin m)).Nonempty then
    Finset.univ.sup' h (fun i => Metric.infDist z (U i))
  else 0

lemma interSet_isClosed {U : Fin m → Set E} (hU : ∀ i, IsClosed (U i)) :
    IsClosed (interSet U) :=
  isClosed_iInter hU

lemma interSet_convex [Module ℝ E] {U : Fin m → Set E} (hU : ∀ i, Convex ℝ (U i)) :
    Convex ℝ (interSet U) :=
  convex_iInter hU

lemma distToInter_nonneg (U : Fin m → Set E) (z : E) :
    0 ≤ distToInter U z :=
  Metric.infDist_nonneg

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

lemma continuous_distToInter (U : Fin m → Set E) :
    Continuous (distToInter U) :=
  Metric.continuous_infDist_pt (interSet U)

lemma continuous_maxViolation (U : Fin m → Set E) :
    Continuous (maxViolation U) := by
  unfold maxViolation
  split_ifs with h
  · generalize (Finset.univ : Finset (Fin m)) = s at h ⊢
    induction h using Finset.Nonempty.cons_induction with
    | singleton i =>
      simpa using Metric.continuous_infDist_pt (U i)
    | cons i s hi hs ih =>
      have hfun : (fun z => (s.cons i hi).sup' (⟨i, Finset.mem_cons_self i s⟩) (fun j => Metric.infDist z (U j))) =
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
      have hzi : z ∈ U i := (Set.mem_iInter.mp hz) i
      rw [Metric.infDist_zero_of_mem hzi]
    · exact le_rfl

lemma maxViolation_eq_zero_of_mem {U : Fin m → Set E} {z : E} (hz : z ∈ interSet U) :
    maxViolation U z = 0 := by
  apply le_antisymm _ (maxViolation_nonneg U z)
  unfold maxViolation
  split_ifs with h
  · rw [Finset.sup'_le_iff]
    intro i _
    rw [Metric.infDist_zero_of_mem ((Set.mem_iInter.mp hz) i)]
  · exact le_rfl

lemma distToInter_eq_zero_iff {U : Fin m → Set E}
    (hS_ne : (interSet U).Nonempty) (hU_cl : ∀ i, IsClosed (U i)) (z : E) :
    distToInter U z = 0 ↔ z ∈ interSet U :=
  ((interSet_isClosed hU_cl).mem_iff_infDist_zero hS_ne).symm

/-- **Lemma 2.1** (`lem:delta-to-d`):
Let `U₁, …, Uₘ ⊆ E` be closed sets in a finite-dimensional real inner product space with
nonempty intersection `S = ⋂_i U_i`. If `(z_k)` is bounded and `δ(z_k) → 0`, then `𝔇(z_k) → 0`. -/
theorem tendsto_distToInter_of_bounded_of_maxViolation [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Fin m → Set E} (hU_cl : ∀ i, IsClosed (U i)) (hS_ne : (interSet U).Nonempty)
    {z : ℕ → E} (hbdd : Bornology.IsBounded (Set.range z))
    (hδ : Tendsto (fun k => maxViolation U (z k)) atTop (𝓝 0)) :
    Tendsto (fun k => distToInter U (z k)) atTop (𝓝 0) := by
  have hU_ne : ∀ i, (U i).Nonempty := fun i =>
    let ⟨s, hs⟩ := hS_ne
    ⟨s, Set.mem_iInter.mp hs i⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra hnot
  push Not at hnot
  have hfreq : ∃ᶠ k in atTop, ε ≤ distToInter U (z k) := by
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨k, hkN, hkε⟩ := hnot N
    exact ⟨k, hkN, by rwa [Real.dist_eq, sub_zero, abs_of_nonneg (distToInter_nonneg U (z k))] at hkε⟩
  obtain ⟨φ, hφ_mono, hφ_ge⟩ := Filter.extraction_of_frequently_atTop hfreq
  have hcomp : IsCompact (closure (Set.range z)) := hbdd.isCompact_closure
  obtain ⟨z_bar, _, ψ, hψ_mono, hψ_tend⟩ :=
    hcomp.tendsto_subseq (fun k => subset_closure (Set.mem_range_self (φ k)))
  have hδ_sub : Tendsto (fun k => maxViolation U (z (φ (ψ k)))) atTop (𝓝 0) :=
    hδ.comp (hφ_mono.comp hψ_mono).tendsto_atTop
  have hδ_lim : Tendsto (fun k => maxViolation U (z (φ (ψ k)))) atTop (𝓝 (maxViolation U z_bar)) :=
    (continuous_maxViolation U).continuousAt.tendsto.comp hψ_tend
  have hδ_zero : maxViolation U z_bar = 0 := tendsto_nhds_unique hδ_lim hδ_sub
  have hz_mem : z_bar ∈ interSet U := (maxViolation_eq_zero_iff hU_ne hU_cl z_bar).mp hδ_zero
  have hd_zero : distToInter U z_bar = 0 := Metric.infDist_zero_of_mem hz_mem
  have hd_lim : Tendsto (fun k => distToInter U (z (φ (ψ k)))) atTop (𝓝 0) := by
    simpa [Function.comp_def, hd_zero] using (continuous_distToInter U).continuousAt.tendsto.comp hψ_tend
  have hge_lim : ε ≤ 0 := ge_of_tendsto' hd_lim (fun k => hφ_ge (ψ k))
  linarith

end InterAndViolation

section LocalDecreaseAndHolder

variable {E : Type*} [NormedAddCommGroup E]
variable {m : ℕ}

/-- **Assumption 2.3** restricted to a subset `D ⊆ E` (cf. Remark 2.4 and Section 4.6 CRM):
`‖T x - s‖^2 ≤ ‖x - s‖^2 - c₀ * δ(x)^2` for all `s ∈ S` and `x ∈ D`. -/
def LocalDecreaseOn (U : Fin m → Set E) (D : Set E) (T : E → E) (c₀ : ℝ) : Prop :=
  0 < c₀ ∧ ∀ s ∈ interSet U, ∀ x ∈ D,
    ‖T x - s‖ ^ 2 ≤ ‖x - s‖ ^ 2 - c₀ * (maxViolation U x) ^ 2

/-- **Assumption 2.3** (Local decrease property):
`‖T x - s‖^2 ≤ ‖x - s‖^2 - c₀ * δ(x)^2` for all `s ∈ S` and `x ∈ E`. -/
def LocalDecrease (U : Fin m → Set E) (T : E → E) (c₀ : ℝ) : Prop :=
  0 < c₀ ∧ ∀ s ∈ interSet U, ∀ x : E,
    ‖T x - s‖ ^ 2 ≤ ‖x - s‖ ^ 2 - c₀ * (maxViolation U x) ^ 2

lemma LocalDecrease.toLocalDecreaseOn {U : Fin m → Set E} {T : E → E} {c₀ : ℝ}
    (h : LocalDecrease U T c₀) (D : Set E) : LocalDecreaseOn U D T c₀ :=
  ⟨h.1, fun s hs x _ => h.2 s hs x⟩

lemma LocalDecreaseOn.quasiNonexpansive {U : Fin m → Set E} {D : Set E} {T : E → E} {c₀ : ℝ}
    (h : LocalDecreaseOn U D T c₀) {s x : E} (hs : s ∈ interSet U) (hx : x ∈ D) :
    ‖T x - s‖ ≤ ‖x - s‖ := by
  have h1 := h.2 s hs x hx
  have h2 : 0 ≤ c₀ * (maxViolation U x) ^ 2 := mul_nonneg (le_of_lt h.1) (sq_nonneg _)
  have hsq : ‖T x - s‖ ^ 2 ≤ ‖x - s‖ ^ 2 := by linarith
  nlinarith [norm_nonneg (T x - s), norm_nonneg (x - s)]

lemma LocalDecreaseOn.fix_of_mem {U : Fin m → Set E} {D : Set E} {T : E → E} {c₀ : ℝ}
    (h : LocalDecreaseOn U D T c₀) {s : E} (hs : s ∈ interSet U) (hD : s ∈ D) :
    T s = s := by
  have h1 := h.2 s hs s hD
  have h2 : 0 ≤ c₀ * (maxViolation U s) ^ 2 := mul_nonneg (le_of_lt h.1) (sq_nonneg _)
  have hsq : ‖T s - s‖ ^ 2 ≤ 0 := by simp at h1; linarith
  have h0 : ‖T s - s‖ = 0 := by nlinarith [norm_nonneg (T s - s)]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

/-- **Definition 2.5**: Fixed-point set `Fix(T) = {x | T x = x}`. -/
def Fix (T : E → E) : Set E := Function.fixedPoints T

/-- **Lemma 2.6** (`lem:FixTS`): Under Assumption 2.3 (with nonempty intersection of closed sets),
`Fix(T) = S`. -/
theorem fixedPoints_eq_interSet {U : Fin m → Set E}
    (hU_cl : ∀ i, IsClosed (U i)) (hS_ne : (interSet U).Nonempty)
    {T : E → E} {c₀ : ℝ} (hT : LocalDecrease U T c₀) :
    Fix T = interSet U := by
  have hU_ne : ∀ i, (U i).Nonempty := fun i =>
    let ⟨s, hs⟩ := hS_ne
    ⟨s, Set.mem_iInter.mp hs i⟩
  ext x
  simp only [Fix, Function.mem_fixedPoints_iff]
  constructor
  · intro hTx
    obtain ⟨s, hs⟩ := hS_ne
    have h1 := hT.2 s hs x
    rw [hTx] at h1
    have h2 : c₀ * (maxViolation U x) ^ 2 ≤ 0 := by linarith
    have h3 : (maxViolation U x) ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right h2 hT.1
    have h4 : maxViolation U x = 0 := by
      nlinarith [maxViolation_nonneg U x]
    exact (maxViolation_eq_zero_iff hU_ne hU_cl x).mp h4
  · intro hx
    exact (hT.toLocalDecreaseOn Set.univ).fix_of_mem hx (Set.mem_univ x)

/-- **Definition 2.7** (`def:holder-regularity`):
The collection `{U_i}` is `γ`-Hölder regular (`γ ∈ (0, 1]`) if on every compact set `K ⊆ E`
there exists `c > 0` such that `𝔇(x) ≤ c * δ(x)^γ` for all `x ∈ K`. -/
def HolderRegular (U : Fin m → Set E) (γ : ℝ) : Prop :=
  0 < γ ∧ γ ≤ 1 ∧ ∀ K : Set E, IsCompact K →
    ∃ c > 0, ∀ x ∈ K, distToInter U x ≤ c * (maxViolation U x) ^ γ

/-- Hölder error bound (2.3) holding on a set `K ⊆ E` with exponent `γ ∈ (0, 1]`
and constant `c > 0`. -/
def HolderErrorBoundOn (U : Fin m → Set E) (K : Set E) (γ c : ℝ) : Prop :=
  0 < γ ∧ γ ≤ 1 ∧ 0 < c ∧ ∀ x ∈ K, distToInter U x ≤ c * (maxViolation U x) ^ γ

lemma HolderRegular.errorBoundOn_ge_one {U : Fin m → Set E} {γ : ℝ}
    (hreg : HolderRegular U γ) {K : Set E} (hK : IsCompact K) :
    ∃ c ≥ 1, HolderErrorBoundOn U K γ c := by
  obtain ⟨hγ0, hγ1, hcomp⟩ := hreg
  obtain ⟨c, hc0, hbound⟩ := hcomp K hK
  refine ⟨max c 1, le_max_right _ _, hγ0, hγ1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro x hx
  calc distToInter U x
      ≤ c * (maxViolation U x) ^ γ := hbound x hx
    _ ≤ max c 1 * (maxViolation U x) ^ γ := by
        gcongr
        · exact Real.rpow_nonneg (maxViolation_nonneg U x) γ
        · exact le_max_left c 1

/-- **Lemma 2.8** (`lem:contraction`, Hölder-EB Induced Contraction):
If `T` satisfies the local decrease inequality at `x` with constant `c₀ > 0` and
`𝔇(x) ≤ c * δ(x)^γ` with `γ ∈ (0, 1]`, `c > 0`, then
`𝔇(T x) ≤ 𝔇(x) * (1 - τ * 𝔇(x)^λ)` where `τ = c₀ / (2 * c^(2 / γ))` and
`λ = 2 * (γ⁻¹ - 1)`. -/
theorem holder_eb_contraction [InnerProductSpace ℝ E] [CompleteSpace E] {U : Fin m → Set E}
    (hU_cl : ∀ i, IsClosed (U i)) (hU_cvx : ∀ i, Convex ℝ (U i))
    (hS_ne : (interSet U).Nonempty)
    {T : E → E} {c₀ γ c : ℝ} (hc₀ : 0 < c₀) (hγ0 : 0 < γ) (_hγ1 : γ ≤ 1) (hc : 0 < c)
    {x : E}
    (hdec : ∀ s ∈ interSet U, ‖T x - s‖ ^ 2 ≤ ‖x - s‖ ^ 2 - c₀ * (maxViolation U x) ^ 2)
    (heb : distToInter U x ≤ c * (maxViolation U x) ^ γ) :
    distToInter U (T x) ≤
      distToInter U x *
        (1 - (c₀ / (2 * c ^ (2 / γ))) * (distToInter U x) ^ (2 * (γ⁻¹ - 1))) := by
  set S := interSet U
  have hS_cl : IsClosed S := interSet_isClosed hU_cl
  have hS_cvx : Convex ℝ S := interSet_convex hU_cvx
  set d := distToInter U x
  set dT := distToInter U (T x)
  set τ := c₀ / (2 * c ^ (2 / γ))
  set lam := 2 * (γ⁻¹ - 1)
  have hd_nonneg : 0 ≤ d := distToInter_nonneg U x
  have hdT_nonneg : 0 ≤ dT := distToInter_nonneg U (T x)
  have hτ_pos : 0 < τ := div_pos hc₀ (mul_pos two_pos (Real.rpow_pos_of_pos hc _))
  -- Apply decrease at s = P_S(x)
  set s := metricProj S x
  have hs : s ∈ S := metricProj_mem hS_ne hS_cl hS_cvx x
  have hxs : ‖x - s‖ = d := metricProj_norm_eq_infDist hS_ne hS_cl hS_cvx x
  have hdT_le_norm : dT ≤ ‖T x - s‖ := by
    rw [← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem hs
  have hsq1 : dT ^ 2 ≤ d ^ 2 - c₀ * (maxViolation U x) ^ 2 := by
    calc dT ^ 2
        ≤ ‖T x - s‖ ^ 2 := sq_le_sq' (by linarith [norm_nonneg (T x - s)]) hdT_le_norm
      _ ≤ ‖x - s‖ ^ 2 - c₀ * (maxViolation U x) ^ 2 := hdec s hs
      _ = d ^ 2 - c₀ * (maxViolation U x) ^ 2 := by rw [hxs]
  by_cases hd0 : d = 0
  · have hT0 : dT ^ 2 ≤ 0 := by
      have hnonneg : 0 ≤ c₀ * (maxViolation U x) ^ 2 :=
        mul_nonneg (le_of_lt hc₀) (sq_nonneg _)
      rw [hd0] at hsq1; linarith
    have hdT0 : dT = 0 := by nlinarith
    simp [hd0, hdT0]
  · have hd_pos : 0 < d := lt_of_le_of_ne hd_nonneg (Ne.symm hd0)
    have hδ_nonneg : 0 ≤ maxViolation U x := maxViolation_nonneg U x
    have hdiv_le : d / c ≤ (maxViolation U x) ^ γ := (div_le_iff₀ hc).2 (by linarith)
    have hpow_le : (d / c) ^ (2 / γ) ≤ (maxViolation U x) ^ 2 := by
      have h2γ_nonneg : 0 ≤ 2 / γ := div_nonneg zero_le_two (le_of_lt hγ0)
      calc (d / c) ^ (2 / γ)
          ≤ ((maxViolation U x) ^ γ) ^ (2 / γ) :=
            Real.rpow_le_rpow (div_nonneg hd_nonneg (le_of_lt hc)) hdiv_le h2γ_nonneg
        _ = (maxViolation U x) ^ (γ * (2 / γ)) := (Real.rpow_mul hδ_nonneg γ (2 / γ)).symm
        _ = (maxViolation U x) ^ (2 : ℝ) := by rw [mul_div_cancel₀ _ (ne_of_gt hγ0)]
        _ = (maxViolation U x) ^ (2 : ℕ) := Real.rpow_two _
    have hsq2 : dT ^ 2 ≤ d ^ 2 * (1 - 2 * τ * d ^ lam) := by
      have hpow_split : (d / c) ^ (2 / γ) = d ^ (2 / γ) / c ^ (2 / γ) :=
        Real.div_rpow hd_nonneg (le_of_lt hc) (2 / γ)
      have hlam_eq : (2 : ℝ) + lam = 2 / γ := by
        simp only [lam]; field_simp; ring
      have hd_rpow : d ^ 2 * d ^ lam = d ^ (2 / γ) := by
        rw [← Real.rpow_two d, ← Real.rpow_add hd_pos, hlam_eq]
      have hc0_eq : c₀ * (d / c) ^ (2 / γ) = d ^ 2 * (2 * τ * d ^ lam) := by
        rw [hpow_split]
        have hc_ne : c ^ (2 / γ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hc _)
        calc c₀ * (d ^ (2 / γ) / c ^ (2 / γ))
            = d ^ (2 / γ) * (c₀ / c ^ (2 / γ)) := by ring
          _ = (d ^ 2 * d ^ lam) * (2 * τ) := by
              rw [hd_rpow]; simp only [τ]; field_simp
          _ = d ^ 2 * (2 * τ * d ^ lam) := by ring
      have h1 : dT ^ 2 ≤ d ^ 2 - c₀ * (d / c) ^ (2 / γ) := by
        nlinarith [hsq1, hpow_le, hc₀]
      linarith
    -- Since dT^2 ≥ 0 and d > 0, we have 1 - 2 τ d^lam ≥ 0, hence 1 - τ d^lam ≥ 0.
    have h1_sub_2τ : 0 ≤ 1 - 2 * τ * d ^ lam := by
      by_contra hlt
      push Not at hlt
      have hneg : d ^ 2 * (1 - 2 * τ * d ^ lam) < 0 :=
        mul_neg_of_pos_of_neg (sq_pos_of_pos hd_pos) hlt
      nlinarith [sq_nonneg dT]
    have h1_sub_τ : 0 ≤ 1 - τ * d ^ lam := by
      have hnonneg : 0 ≤ τ * d ^ lam :=
        mul_nonneg (le_of_lt hτ_pos) (Real.rpow_nonneg hd_nonneg lam)
      linarith
    have hsq3 : dT ^ 2 ≤ (d * (1 - τ * d ^ lam)) ^ 2 := by
      have h1 : 1 - 2 * τ * d ^ lam ≤ (1 - τ * d ^ lam) ^ 2 := by
        nlinarith [sq_nonneg (τ * d ^ lam)]
      calc dT ^ 2
          ≤ d ^ 2 * (1 - 2 * τ * d ^ lam) := hsq2
        _ ≤ d ^ 2 * (1 - τ * d ^ lam) ^ 2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg d)
        _ = (d * (1 - τ * d ^ lam)) ^ 2 := by ring
    have hrhs_nonneg : 0 ≤ d * (1 - τ * d ^ lam) := mul_nonneg hd_nonneg h1_sub_τ
    nlinarith

end LocalDecreaseAndHolder

end Halpern
