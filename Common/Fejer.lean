import Common.Projections
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Order.LiminfLimsup

/-!
# Fejér Monotonicity and Linear / Superlinear Convergence (`Common.Fejer`)

This module formalizes **Proposition 1 (`prop:fejer`)** of Barros (*Deep Centralization for
the CRM*, `ecCRM/manuscript.tex`), proved entirely from first principles:

* `IsFejerMonotone S z`: `∀ s ∈ S, ∀ k, ‖z (k + 1) - s‖ ≤ ‖z k - s‖`.
* **Part (i)** (`IsFejerMonotone.tendsto_of_tendsto_maxGap`,
  `IsFejerMonotone.tendsto_of_tendsto_infDist`): if `δ(z_k) → 0` (or `dist(z_k, S) → 0`),
  then `(z_k)` converges to some `z̄ ∈ S`.
* **Part (ii)** (`IsFejerMonotone.norm_sub_le_two_infDist`): if `z_k → z̄`, then for every
  `k`, `‖z_k - z̄‖ ≤ 2 * dist(z_k, S)`, i.e., `dist(z_k, S) ≥ (1 / 2) * ‖z_k - z̄‖`.
* **Part (iii) — Linear case** (`IsFejerMonotone.rlinear_of_qlinear_dist`): if
  `dist(z_k, S)` converges Q-linearly to `0` with asymptotic constant `≤ ρ < 1`, then
  `(z_k)` converges R-linearly to some `z̄ ∈ S` with the same asymptotic constant `≤ ρ`.
* **Part (iii) — Superlinear case** (`IsFejerMonotone.superlinear_of_superlinear_dist`):
  if `dist(z_k, S)` converges superlinearly to `0`, then `(z_k)` converges superlinearly
  to `z̄ ∈ S`.
-/

open Set Metric Filter Topology Real
open scoped RealInnerProductSpace

namespace Common

section Fejer

variable {E : Type*} [NormedAddCommGroup E]

/-- A sequence `(z_k)` is Fejér monotone with respect to `S` if
`‖z_{k+1} - s‖ ≤ ‖z_k - s‖` for all `s ∈ S` and all `k`. -/
def IsFejerMonotone (S : Set E) (z : ℕ → E) : Prop :=
  ∀ s ∈ S, ∀ k : ℕ, ‖z (k + 1) - s‖ ≤ ‖z k - s‖

lemma IsFejerMonotone.antitone {S : Set E} {z : ℕ → E}
    (hf : IsFejerMonotone S z) {s : E} (hs : s ∈ S) :
    Antitone (fun k => ‖z k - s‖) :=
  antitone_nat_of_succ_le (hf s hs)

lemma IsFejerMonotone.norm_sub_le_of_le {S : Set E} {z : ℕ → E}
    (hf : IsFejerMonotone S z) {s : E} (hs : s ∈ S) {k j : ℕ} (hkj : k ≤ j) :
    ‖z j - s‖ ≤ ‖z k - s‖ :=
  hf.antitone hs hkj

lemma IsFejerMonotone.isBounded {S : Set E} {z : ℕ → E}
    (hS_ne : S.Nonempty) (hf : IsFejerMonotone S z) :
    Bornology.IsBounded (Set.range z) := by
  obtain ⟨s, hs⟩ := hS_ne
  refine (Metric.isBounded_closedBall (x := s) (r := ‖z 0 - s‖)).subset ?_
  rintro _ ⟨k, rfl⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact hf.norm_sub_le_of_le hs (Nat.zero_le k)

/-- If a Fejér monotone sequence visits `S` at step `k`, it remains stationary thereafter. -/
lemma IsFejerMonotone.eq_of_mem {S : Set E} {z : ℕ → E}
    (hf : IsFejerMonotone S z) {k : ℕ} (hk : z k ∈ S) {j : ℕ} (hkj : k ≤ j) :
    z j = z k := by
  have hle := hf.norm_sub_le_of_le hk hkj
  rw [sub_self, norm_zero] at hle
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))

/-- If a Fejér monotone sequence has a cluster point `z̄ ∈ S`, then the entire sequence
converges to `z̄`. -/
lemma IsFejerMonotone.tendsto_of_subseq_mem {S : Set E} {z : ℕ → E}
    (hf : IsFejerMonotone S z) {zbar : E} (hzbar : zbar ∈ S)
    {φ : ℕ → ℕ} (hφ : Tendsto (z ∘ φ) atTop (𝓝 zbar)) :
    Tendsto z atTop (𝓝 zbar) := by
  rw [Metric.tendsto_atTop] at hφ ⊢
  intro ε hε
  obtain ⟨M, hM⟩ := hφ ε hε
  refine ⟨φ M, fun k hk => ?_⟩
  rw [dist_eq_norm]
  have h1 : ‖z k - zbar‖ ≤ ‖z (φ M) - zbar‖ := hf.norm_sub_le_of_le hzbar hk
  have h2 : ‖z (φ M) - zbar‖ < ε := by
    simpa [Function.comp_def, dist_eq_norm] using hM M le_rfl
  exact lt_of_le_of_lt h1 h2

/-- **Proposition 1 (i)** (two-set feasibility gap form):
If `(z_k)` is Fejér monotone wrt `S = X ∩ Y` (`X, Y` closed, `S ≠ ∅`) in a finite-dimensional
space and `maxGap X Y (z_k) → 0`, then `(z_k)` converges to some `z̄ ∈ S`. -/
theorem IsFejerMonotone.tendsto_of_tendsto_maxGap [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X Y : Set E} (hX_cl : IsClosed X) (hY_cl : IsClosed Y) (hS_ne : (X ∩ Y).Nonempty)
    {z : ℕ → E} (hf : IsFejerMonotone (X ∩ Y) z)
    (hgap : Tendsto (fun k => maxGap X Y (z k)) atTop (𝓝 0)) :
    ∃ zbar ∈ X ∩ Y, Tendsto z atTop (𝓝 zbar) := by
  have hX_ne : X.Nonempty := hS_ne.mono Set.inter_subset_left
  have hY_ne : Y.Nonempty := hS_ne.mono Set.inter_subset_right
  have hcomp : IsCompact (closure (Set.range z)) := (hf.isBounded hS_ne).isCompact_closure
  obtain ⟨zbar, _, φ, hφ_mono, hφ_tend⟩ :=
    hcomp.tendsto_subseq (fun k => subset_closure (Set.mem_range_self k))
  have hgap_sub : Tendsto (fun k => maxGap X Y (z (φ k))) atTop (𝓝 0) :=
    hgap.comp hφ_mono.tendsto_atTop
  have hgap_lim : Tendsto (fun k => maxGap X Y (z (φ k))) atTop (𝓝 (maxGap X Y zbar)) :=
    (continuous_maxGap X Y).continuousAt.tendsto.comp hφ_tend
  have hgap0 : maxGap X Y zbar = 0 := tendsto_nhds_unique hgap_lim hgap_sub
  have hzbar : zbar ∈ X ∩ Y := (maxGap_eq_zero_iff hX_ne hY_ne hX_cl hY_cl zbar).mp hgap0
  exact ⟨zbar, hzbar, hf.tendsto_of_subseq_mem hzbar hφ_tend⟩

/-- **Proposition 1 (i)** (distance-to-`S` form):
If `(z_k)` is Fejér monotone wrt a nonempty closed set `S` in a finite-dimensional space
and `dist(z_k, S) → 0`, then `(z_k)` converges to some `z̄ ∈ S`. -/
theorem IsFejerMonotone.tendsto_of_tendsto_infDist [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Set E} (hS_ne : S.Nonempty) (hS_cl : IsClosed S)
    {z : ℕ → E} (hf : IsFejerMonotone S z)
    (hdist : Tendsto (fun k => Metric.infDist (z k) S) atTop (𝓝 0)) :
    ∃ zbar ∈ S, Tendsto z atTop (𝓝 zbar) := by
  have hcomp : IsCompact (closure (Set.range z)) := (hf.isBounded hS_ne).isCompact_closure
  obtain ⟨zbar, _, φ, hφ_mono, hφ_tend⟩ :=
    hcomp.tendsto_subseq (fun k => subset_closure (Set.mem_range_self k))
  have hd_sub : Tendsto (fun k => Metric.infDist (z (φ k)) S) atTop (𝓝 0) :=
    hdist.comp hφ_mono.tendsto_atTop
  have hd_lim : Tendsto (fun k => Metric.infDist (z (φ k)) S) atTop (𝓝 (Metric.infDist zbar S)) :=
    (Metric.continuous_infDist_pt S).continuousAt.tendsto.comp hφ_tend
  have hd0 : Metric.infDist zbar S = 0 := tendsto_nhds_unique hd_lim hd_sub
  have hzbar : zbar ∈ S := (hS_cl.mem_iff_infDist_zero hS_ne).mpr hd0
  exact ⟨zbar, hzbar, hf.tendsto_of_subseq_mem hzbar hφ_tend⟩

/-- **Proposition 1 (ii)**: If `(z_k)` is Fejér monotone wrt a nonempty closed convex set `S`
in a Hilbert space and `z_k → z̄`, then for every `k`,
`(1 / 2) * ‖z_k - z̄‖ ≤ dist(z_k, S)` (equivalently `‖z_k - z̄‖ ≤ 2 * dist(z_k, S)`). -/
theorem IsFejerMonotone.norm_sub_le_two_infDist [InnerProductSpace ℝ E] [CompleteSpace E]
    {S : Set E} (hS_ne : S.Nonempty) (hS_cl : IsClosed S) (hS_cvx : Convex ℝ S)
    {z : ℕ → E} (hf : IsFejerMonotone S z) {zbar : E} (htend : Tendsto z atTop (𝓝 zbar)) (k : ℕ) :
    ‖z k - zbar‖ ≤ 2 * Metric.infDist (z k) S := by
  set pk := metricProj S (z k)
  have hpk : pk ∈ S := metricProj_mem hS_ne hS_cl hS_cvx (z k)
  have hnorm_tend : Tendsto (fun j => ‖z j - pk‖) atTop (𝓝 ‖zbar - pk‖) :=
    (htend.sub tendsto_const_nhds).norm
  have hlim_le : ‖zbar - pk‖ ≤ ‖z k - pk‖ := by
    refine le_of_tendsto hnorm_tend ?_
    rw [Filter.eventually_atTop]
    exact ⟨k, fun j hkj => hf.norm_sub_le_of_le hpk hkj⟩
  have htri : ‖z k - zbar‖ ≤ ‖z k - pk‖ + ‖zbar - pk‖ := by
    have heq : z k - zbar = (z k - pk) - (zbar - pk) := by abel
    rw [heq]; exact norm_sub_le _ _
  rw [metricProj_norm_eq_infDist hS_ne hS_cl hS_cvx (z k)] at htri hlim_le
  linarith

/-- **Proposition 1 (iii) — Linear case**:
If `(z_k)` is Fejér monotone wrt a nonempty closed convex set `S` in a finite-dimensional real
Hilbert space, and `(dist(z_k, S))` converges Q-linearly to `0` with asymptotic constant `≤ ρ < 1`
(i.e. `∀ ε > 0, ∀ᶠ k, dist(z_{k+1}, S) ≤ (ρ + ε) * dist(z_k, S)`), then there exists `z̄ ∈ S`
such that `z_k → z̄` R-linearly with asymptotic constant `≤ ρ`:
1. for every `r > ρ`, there exists `C > 0` such that `∀ k, ‖z_k - z̄‖ ≤ C * r ^ k`, and
2. `limsup_k ‖z_k - z̄‖ ^ (1 / (k : ℝ)) ≤ ρ`. -/
theorem IsFejerMonotone.rlinear_of_qlinear_dist [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Set E} (hS_ne : S.Nonempty) (hS_cl : IsClosed S) (hS_cvx : Convex ℝ S)
    {z : ℕ → E} (hf : IsFejerMonotone S z) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hq : ∀ ε > 0, ∀ᶠ k in atTop, Metric.infDist (z (k + 1)) S ≤ (ρ + ε) * Metric.infDist (z k) S) :
    ∃ zbar ∈ S, Tendsto z atTop (𝓝 zbar) ∧
      (∀ r > ρ, ∃ C > 0, ∀ k : ℕ, ‖z k - zbar‖ ≤ C * r ^ k) ∧
      limsup (fun k : ℕ => ‖z k - zbar‖ ^ ((1 : ℝ) / (k : ℝ))) atTop ≤ ρ := by
  -- First show dist(z_k, S) → 0 using r₀ = (ρ + 1) / 2 ∈ (ρ, 1)
  have hdist_geom : ∀ r > ρ, ∃ K : ℕ, ∀ n : ℕ,
      Metric.infDist (z (K + n)) S ≤ r ^ n * Metric.infDist (z K) S := by
    intro r hr
    have hev := hq (r - ρ) (sub_pos.mpr hr)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨K, hK⟩ := hev
    refine ⟨K, fun n => ?_⟩
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep := hK (K + n) (Nat.le_add_right K n)
      rw [add_sub_cancel] at hstep
      rw [← Nat.add_assoc, pow_succ']
      calc Metric.infDist (z (K + n + 1)) S
          ≤ r * Metric.infDist (z (K + n)) S := hstep
        _ ≤ r * (r ^ n * Metric.infDist (z K) S) :=
            mul_le_mul_of_nonneg_left ih (by linarith)
        _ = r * r ^ n * Metric.infDist (z K) S := by ring
  have hdist_zero : Tendsto (fun k => Metric.infDist (z k) S) atTop (𝓝 0) := by
    set r₀ := (ρ + 1) / 2
    have hr₀_gt : ρ < r₀ := by simp only [r₀]; linarith
    have hr₀_lt1 : r₀ < 1 := by simp only [r₀]; linarith
    have hr₀_nn : 0 ≤ r₀ := by simp only [r₀]; linarith
    obtain ⟨K, hK⟩ := hdist_geom r₀ hr₀_gt
    have hpow : Tendsto (fun n : ℕ => r₀ ^ n * Metric.infDist (z K) S) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀_nn hr₀_lt1).mul_const
        (Metric.infDist (z K) S)
    have hshift : Tendsto (fun n : ℕ => Metric.infDist (z (K + n)) S) atTop (𝓝 0) :=
      squeeze_zero (fun _ => Metric.infDist_nonneg) hK hpow
    rw [Metric.tendsto_atTop] at hshift ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hshift ε hε
    refine ⟨K + N, fun k hk => ?_⟩
    have hkeq : k = K + (k - K) := (Nat.add_sub_of_le (le_trans (Nat.le_add_right K N) hk)).symm
    rw [hkeq]
    exact hN (k - K) (Nat.le_sub_of_add_le' hk)
  obtain ⟨zbar, hzbar, htend⟩ := hf.tendsto_of_tendsto_infDist hS_ne hS_cl hdist_zero
  -- R-linear bound for every r > ρ
  have hrlin : ∀ r > ρ, ∃ C > 0, ∀ k : ℕ, ‖z k - zbar‖ ≤ C * r ^ k := by
    intro r hr
    have hr_pos : 0 < r := lt_of_le_of_lt hρ0 hr
    obtain ⟨K, hK⟩ := hdist_geom r hr
    have hne : (Finset.range (K + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos K)⟩
    set C₁ := (Finset.range (K + 1)).sup' hne (fun k => ‖z k - zbar‖ / r ^ k)
    set C₂ := 2 * Metric.infDist (z K) S / r ^ K
    set C := max (max C₁ C₂) 1
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine ⟨C, hC_pos, fun k => ?_⟩
    by_cases hk : k ≤ K
    · have hmem : k ∈ Finset.range (K + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
      have h1 : ‖z k - zbar‖ / r ^ k ≤ C₁ := Finset.le_sup' (fun j => ‖z j - zbar‖ / r ^ j) hmem
      have h2 : ‖z k - zbar‖ / r ^ k ≤ C := le_trans (le_trans h1 (le_max_left _ _)) (le_max_left _ _)
      exact (div_le_iff₀ (pow_pos hr_pos k)).mp h2
    · have hKk : K ≤ k := by omega
      have h1 := hf.norm_sub_le_two_infDist hS_ne hS_cl hS_cvx htend k
      have h2 := hK (k - K)
      rw [Nat.add_sub_of_le hKk] at h2
      have hpow_eq : r ^ (k - K) = r ^ k / r ^ K := by
        rw [eq_div_iff (ne_of_gt (pow_pos hr_pos K)), ← pow_add, Nat.sub_add_cancel hKk]
      have h3 : ‖z k - zbar‖ ≤ C₂ * r ^ k := by
        calc ‖z k - zbar‖
            ≤ 2 * Metric.infDist (z k) S := h1
          _ ≤ 2 * (r ^ (k - K) * Metric.infDist (z K) S) := by linarith
          _ = 2 * ((r ^ k / r ^ K) * Metric.infDist (z K) S) := by rw [hpow_eq]
          _ = C₂ * r ^ k := by simp only [C₂]; ring
      have hC₂_le : C₂ ≤ C := le_trans (le_max_right C₁ C₂) (le_max_left _ _)
      exact le_trans h3 (mul_le_mul_of_nonneg_right hC₂_le (pow_nonneg (le_of_lt hr_pos) k))
  -- Root-test limsup bound: limsup_k ‖z_k - z̄‖^(1/k) ≤ ρ
  have hlimsup : limsup (fun k : ℕ => ‖z k - zbar‖ ^ ((1 : ℝ) / (k : ℝ))) atTop ≤ ρ := by
    have hcobdd : IsCoboundedUnder (· ≤ ·) atTop
        (fun k : ℕ => ‖z k - zbar‖ ^ ((1 : ℝ) / (k : ℝ))) := by
      refine ⟨0, fun a ha => ?_⟩
      rw [Filter.eventually_map] at ha
      obtain ⟨k, hk⟩ := ha.exists
      exact le_trans (Real.rpow_nonneg (norm_nonneg _) _) hk
    apply le_of_forall_pos_le_add
    intro ε hε
    set r := ρ + ε / 2
    have hr_gt : ρ < r := by simp only [r]; linarith
    have hr_pos : 0 < r := lt_of_le_of_lt hρ0 hr_gt
    obtain ⟨C, hC_pos, hC⟩ := hrlin r hr_gt
    have hCroot : Tendsto (fun k : ℕ => C ^ ((1 : ℝ) / (k : ℝ))) atTop (𝓝 1) := by
      have hinv : Tendsto (fun k : ℕ => (1 : ℝ) / (k : ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_atTop_nhds_zero_nat
      have hcont : ContinuousAt (fun t : ℝ => C ^ t) 0 :=
        Real.continuousAt_const_rpow (ne_of_gt hC_pos)
      have hcomp : Tendsto ((fun t : ℝ => C ^ t) ∘ (fun k : ℕ => (1 : ℝ) / (k : ℝ))) atTop (𝓝 (C ^ (0 : ℝ))) :=
        hcont.tendsto.comp hinv
      simpa [Function.comp_def] using hcomp
    have hprod : Tendsto (fun k : ℕ => C ^ ((1 : ℝ) / (k : ℝ)) * r) atTop (𝓝 r) := by
      simpa using hCroot.mul_const r
    have hev_prod : ∀ᶠ k : ℕ in atTop, C ^ ((1 : ℝ) / (k : ℝ)) * r ≤ ρ + ε :=
      hprod.eventually (Iic_mem_nhds (by simp only [r]; linarith))
    have hev_pos : ∀ᶠ k : ℕ in atTop, (0 : ℕ) < k := Filter.eventually_gt_atTop 0
    refine limsup_le_of_le hcobdd ?_
    filter_upwards [hev_prod, hev_pos] with k hk_prod hk_pos
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hk_pos)
    have h1 := Real.rpow_le_rpow (norm_nonneg _) (hC k) (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
    rw [Real.mul_rpow (le_of_lt hC_pos) (pow_nonneg (le_of_lt hr_pos) k),
      ← Real.rpow_natCast r k, ← Real.rpow_mul (le_of_lt hr_pos),
      mul_one_div_cancel hk_ne, Real.rpow_one] at h1
    exact le_trans h1 hk_prod
  exact ⟨zbar, hzbar, htend, hrlin, hlimsup⟩

/-- **Proposition 1 (iii) — Superlinear case**:
If `(z_k)` is Fejér monotone wrt a nonempty closed convex set `S` in a finite-dimensional
Hilbert space and `(dist(z_k, S))` converges superlinearly to `0`
(`∀ ε > 0, ∀ᶠ k, dist(z_{k+1}, S) ≤ ε * dist(z_k, S)`), then there exists `z̄ ∈ S` such that
`z_k → z̄` superlinearly:
1. `∀ ε > 0, ∀ᶠ k, ‖z_{k+1} - z̄‖ ≤ ε * ‖z_k - z̄‖`, and
2. `Tendsto (fun k => ‖z_{k+1} - z̄‖ / ‖z_k - z̄‖) atTop (𝓝 0)` (note: even when `z_k = z̄`
   eventually, `0 / 0 = 0` in Lean, so this holds unconditionally!). -/
theorem IsFejerMonotone.superlinear_of_superlinear_dist [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {S : Set E} (hS_ne : S.Nonempty) (hS_cl : IsClosed S) (hS_cvx : Convex ℝ S)
    {z : ℕ → E} (hf : IsFejerMonotone S z)
    (hsup : ∀ ε > 0, ∀ᶠ k in atTop, Metric.infDist (z (k + 1)) S ≤ ε * Metric.infDist (z k) S) :
    ∃ zbar ∈ S, Tendsto z atTop (𝓝 zbar) ∧
      (∀ ε > 0, ∀ᶠ k in atTop, ‖z (k + 1) - zbar‖ ≤ ε * ‖z k - zbar‖) ∧
      Tendsto (fun k => ‖z (k + 1) - zbar‖ / ‖z k - zbar‖) atTop (𝓝 0) := by
  -- Apply linear case with ρ = 0 to get zbar ∈ S and z_k → zbar!
  have hq0 : ∀ ε > 0, ∀ᶠ k in atTop, Metric.infDist (z (k + 1)) S ≤ (0 + ε) * Metric.infDist (z k) S := by
    intro ε hε; simpa using hsup ε hε
  obtain ⟨zbar, hzbar, htend, _, _⟩ :=
    hf.rlinear_of_qlinear_dist hS_ne hS_cl hS_cvx le_rfl zero_lt_one hq0
  have hsup_iter : ∀ ε > 0, ∀ᶠ k in atTop, ‖z (k + 1) - zbar‖ ≤ ε * ‖z k - zbar‖ := by
    intro ε hε
    filter_upwards [hsup (ε / 2) (half_pos hε)] with k hk
    have h1 : ‖z (k + 1) - zbar‖ ≤ 2 * Metric.infDist (z (k + 1)) S :=
      hf.norm_sub_le_two_infDist hS_ne hS_cl hS_cvx htend (k + 1)
    have h2 : Metric.infDist (z k) S ≤ ‖z k - zbar‖ := by
      rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hzbar
    calc ‖z (k + 1) - zbar‖
        ≤ 2 * Metric.infDist (z (k + 1)) S := h1
      _ ≤ 2 * ((ε / 2) * Metric.infDist (z k) S) := by linarith
      _ = ε * Metric.infDist (z k) S := by ring
      _ ≤ ε * ‖z k - zbar‖ := mul_le_mul_of_nonneg_left h2 (le_of_lt hε)
  have hquot : Tendsto (fun k => ‖z (k + 1) - zbar‖ / ‖z k - zbar‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hev := hsup_iter (ε / 2) (half_pos hε)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    refine ⟨N, fun k hk => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))]
    by_cases h0 : ‖z k - zbar‖ = 0
    · rw [h0, div_zero]; exact hε
    · have hpos : 0 < ‖z k - zbar‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hdiv : ‖z (k + 1) - zbar‖ / ‖z k - zbar‖ ≤ ε / 2 :=
        (div_le_iff₀ hpos).mpr (hN k hk)
      linarith
  exact ⟨zbar, hzbar, htend, hsup_iter, hquot⟩

end Fejer

end Common
