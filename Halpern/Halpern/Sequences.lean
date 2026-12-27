import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Order.LiminfLimsup
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.PSeries

/-!
# Stepsize Assumptions and Scalar Sequence Lemmas

This module formalizes the scalar sequence results from Sections 2 and 3 of Barros et al.:

* **Assumption 2.10** (`StepsizeSeq`): stepsize requirements `(α_k) ⊂ (0, 1]`, `α_k → 0`,
  `limsup (1/α_{k+1} - 1/α_k) < 2`, and `α_k / α_{k+1} → 1`.
* **Lemma 2.11** (`StepsizeSeq.sum_tendsto_atTop`, `StepsizeSeq.rpow_diff_div_eventually_le`,
  `StepsizeSeq.rpow_diff_div_limsup_le_zero`, `StepsizeSeq.weighted_contraction`).
* **Lemma 2.12** (`limit_contraction`, `limit_contraction_tendsto_zero`): consequence of
  Xu's scalar sequence lemma, proved directly from first principles.
* **Lemma 2.13** (`order_recursion`, `order_recursion_isBigO`): sharp asymptotic order for
  the nonlinear recursion `β_{k+1} ≤ α_k M + β_k (1 - τ β_k^λ)`, together with
  **Remark 2.14** (`order_recursion_tight`).
* **Lemma 3.1** (`tendsto_zero_of_subseq_implication`): convergence of a nonnegative
  sequence under an averaged decrease and a subsequence implication.
-/

open Filter Topology BigOperators Finset Real

namespace Halpern

/-! ### Elementary `rpow` convexity/concavity inequalities via weighted AM-GM -/

/-- Concavity inequality for `t ↦ t^p` (`p ∈ (0, 1]`):
for `a > 0, b > 0`, `a^p - b^p ≤ p * b^(p - 1) * (a - b)`. -/
lemma rpow_sub_le_mul_sub {p a b : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (ha : 0 < a) (hb : 0 < b) :
    a ^ p - b ^ p ≤ p * b ^ (p - 1) * (a - b) := by
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hab : 0 ≤ a / b := div_nonneg (le_of_lt ha) (le_of_lt hb)
  have hy := Real.geom_mean_le_arith_mean2_weighted (le_of_lt hp0) h1p hab zero_le_one
    (add_sub_cancel p 1)
  rw [Real.one_rpow, mul_one, mul_one] at hy
  -- hy : (a / b) ^ p ≤ p * (a / b) + (1 - p)
  have hbp : 0 < b ^ p := Real.rpow_pos_of_pos hb p
  have hmul : b ^ p * (a / b) ^ p ≤ b ^ p * (p * (a / b) + (1 - p)) :=
    mul_le_mul_of_nonneg_left hy (le_of_lt hbp)
  have hlhs : b ^ p * (a / b) ^ p = a ^ p := by
    rw [Real.div_rpow (le_of_lt ha) (le_of_lt hb) p, mul_div_cancel₀ _ (ne_of_gt hbp)]
  have hrhs : b ^ p * (p * (a / b) + (1 - p)) = b ^ p + p * b ^ (p - 1) * (a - b) := by
    have hbp1 : b ^ (p - 1) = b ^ p / b := by
      rw [Real.rpow_sub hb, Real.rpow_one]
    rw [hbp1]
    have hbne : b ≠ 0 := ne_of_gt hb
    field_simp
    ring
  linarith

/-- Convexity inequality for `t ↦ t^(1 + λ)` (`λ ≥ 0`):
for `z ≥ 0, ℓ > 0`, `ℓ^(1 + λ) - z^(1 + λ) ≤ (1 + λ) * ℓ^λ * (ℓ - z)`. -/
lemma rpow_one_add_sub_le {lam z l : ℝ} (hlam : 0 ≤ lam) (hz : 0 ≤ z) (hl : 0 < l) :
    l ^ (1 + lam) - z ^ (1 + lam) ≤ (1 + lam) * l ^ lam * (l - z) := by
  set q := 1 + lam
  have hq1 : 1 ≤ q := by linarith
  have hq0 : 0 < q := by linarith
  have hp0 : 0 ≤ 1 / q := div_nonneg zero_le_one (le_of_lt hq0)
  have hp1 : 0 ≤ 1 - 1 / q := sub_nonneg.mpr ((div_le_one hq0).mpr hq1)
  have hx : 0 ≤ z / l := div_nonneg hz (le_of_lt hl)
  have hxq : 0 ≤ (z / l) ^ q := Real.rpow_nonneg hx q
  have hy := Real.geom_mean_le_arith_mean2_weighted hp0 hp1 hxq zero_le_one
    (add_sub_cancel (1 / q) 1)
  rw [Real.one_rpow, mul_one, mul_one, ← Real.rpow_mul hx, mul_one_div_cancel (ne_of_gt hq0),
    Real.rpow_one] at hy
  -- hy : z / l ≤ (1 / q) * (z / l)^q + (1 - 1 / q)
  have hmulq : q * (z / l) ≤ (z / l) ^ q + (q - 1) := by
    have h1 := mul_le_mul_of_nonneg_left hy (le_of_lt hq0)
    have hqne : q ≠ 0 := ne_of_gt hq0
    have h2 : q * (1 / q * (z / l) ^ q + (1 - 1 / q)) = (z / l) ^ q + (q - 1) := by
      field_simp
    linarith
  have h1 : 1 - (z / l) ^ q ≤ q * (1 - z / l) := by linarith
  have hlq : 0 < l ^ q := Real.rpow_pos_of_pos hl q
  have hmul : l ^ q * (1 - (z / l) ^ q) ≤ l ^ q * (q * (1 - z / l)) :=
    mul_le_mul_of_nonneg_left h1 (le_of_lt hlq)
  have hlhs : l ^ q * (1 - (z / l) ^ q) = l ^ q - z ^ q := by
    rw [mul_sub, mul_one, Real.div_rpow hz (le_of_lt hl) q, mul_div_cancel₀ _ (ne_of_gt hlq)]
  have hrhs : l ^ q * (q * (1 - z / l)) = q * l ^ lam * (l - z) := by
    have hlq_eq : l ^ q = l * l ^ lam := by
      simp only [q]; rw [Real.rpow_add hl, Real.rpow_one]
    rw [hlq_eq]
    have hlne : l ≠ 0 := ne_of_gt hl
    field_simp
  linarith

/-! ### Assumption 2.10 and Lemma 2.11 -/

/-- **Assumption 2.10** (`ass:alphan`):
Stepsize sequence `(α_k)` satisfying:
(i) `α_k ∈ (0, 1]`,
(ii) `α_k → 0`,
(iii) `limsup_{k → ∞} (1 / α_{k+1} - 1 / α_k) < 2` (expressed without junk-value ambiguity as
      `∃ M < 2, ∀ᶠ k, 1 / α (k + 1) - 1 / α k ≤ M`),
(iv) `lim_{k → ∞} (α_k / α_{k+1}) = 1`. -/
structure StepsizeSeq (α : ℕ → ℝ) : Prop where
  mem_Ioc : ∀ k, 0 < α k ∧ α k ≤ 1
  tendsto_zero : Tendsto α atTop (𝓝 0)
  bdd_inv_diff : ∃ M < (2 : ℝ), ∀ᶠ k in atTop, 1 / α (k + 1) - 1 / α k ≤ M
  tendsto_ratio : Tendsto (fun k => α k / α (k + 1)) atTop (𝓝 1)

namespace StepsizeSeq

variable {α : ℕ → ℝ}

lemma pos (hα : StepsizeSeq α) (k : ℕ) : 0 < α k := (hα.mem_Ioc k).1

lemma le_one (hα : StepsizeSeq α) (k : ℕ) : α k ≤ 1 := (hα.mem_Ioc k).2

lemma ne_zero (hα : StepsizeSeq α) (k : ℕ) : α k ≠ 0 := ne_of_gt (hα.pos k)

/-- The inverse-difference sequence `1/α_{k+1} - 1/α_k` is eventually bounded above. -/
lemma inv_diff_isBoundedUnder (hα : StepsizeSeq α) :
    IsBoundedUnder (· ≤ ·) atTop (fun k => 1 / α (k + 1) - 1 / α k) := by
  obtain ⟨M, _, hM⟩ := hα.bdd_inv_diff
  exact ⟨M, hM⟩

/-- Every asymptotic upper bound `a` on `1/α_{k+1} - 1/α_k` satisfies `0 ≤ a`,
since `1/α_k > 0` for all `k`. -/
lemma inv_diff_eventually_le_nonneg (hα : StepsizeSeq α) {a : ℝ}
    (ha : ∀ᶠ k in atTop, 1 / α (k + 1) - 1 / α k ≤ a) : 0 ≤ a := by
  by_contra hneg
  push Not at hneg
  rw [Filter.eventually_atTop] at ha
  obtain ⟨K, hK⟩ := ha
  have hind : ∀ n : ℕ, 1 / α (K + n) ≤ 1 / α K + (n : ℝ) * a := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep := hK (K + n) (Nat.le_add_right K n)
      rw [← Nat.add_assoc]
      push_cast
      linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((1 / α K) / (-a))
  have h1 : 1 / α K < (N : ℝ) * (-a) := (div_lt_iff₀ (neg_pos.mpr hneg)).mp hN
  have h2 := hind N
  have hpos : 0 < 1 / α (K + N) := div_pos zero_lt_one (hα.pos (K + N))
  linarith

lemma inv_diff_isCoboundedUnder (hα : StepsizeSeq α) :
    IsCoboundedUnder (· ≤ ·) atTop (fun k => 1 / α (k + 1) - 1 / α k) :=
  ⟨0, fun _ ha => hα.inv_diff_eventually_le_nonneg ha⟩

lemma inv_diff_limsup_nonneg (hα : StepsizeSeq α) :
    0 ≤ limsup (fun k => 1 / α (k + 1) - 1 / α k) atTop :=
  le_limsup_of_le hα.inv_diff_isBoundedUnder (fun _ ha => hα.inv_diff_eventually_le_nonneg ha)

lemma inv_diff_limsup_lt_two (hα : StepsizeSeq α) :
    limsup (fun k => 1 / α (k + 1) - 1 / α k) atTop < 2 := by
  obtain ⟨M, hM2, hM⟩ := hα.bdd_inv_diff
  exact lt_of_le_of_lt (limsup_le_of_le hα.inv_diff_isCoboundedUnder hM) hM2

/-- **Lemma 2.11 (i)**: `∑_{k} α_k = ∞`. -/
theorem sum_tendsto_atTop (hα : StepsizeSeq α) :
    Tendsto (fun N => ∑ k ∈ Finset.range N, α k) atTop atTop := by
  obtain ⟨M, hM2, hM⟩ := hα.bdd_inv_diff
  rw [Filter.eventually_atTop] at hM
  obtain ⟨K, hK⟩ := hM
  have hinv_le : ∀ n : ℕ, 1 / α (K + n) ≤ 1 / α K + 2 * (n : ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep := hK (K + n) (Nat.le_add_right K n)
      rw [← Nat.add_assoc]
      push_cast
      linarith
  set C : ℝ := max (1 / α K) 2
  have hC_pos : 0 < C := lt_of_lt_of_le two_pos (le_max_right _ _)
  have hterm : ∀ n : ℕ, (1 / C) * (1 / ((n : ℝ) + 1)) ≤ α (K + n) := by
    intro n
    have h1 : 1 / α (K + n) ≤ C * ((n : ℝ) + 1) := by
      have hle1 : 1 / α K ≤ C := le_max_left _ _
      have hle2 : 2 ≤ C := le_max_right _ _
      have h3 := hinv_le n
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hpos1 : 0 < 1 / α (K + n) := div_pos zero_lt_one (hα.pos (K + n))
    have hpos2 : 0 < C * ((n : ℝ) + 1) := mul_pos hC_pos (by positivity)
    have hinv := (one_div_le_one_div hpos2 hpos1).mpr h1
    rw [one_div_one_div, ← one_div_mul_one_div] at hinv
    exact hinv
  have hharm : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (1 : ℝ) / ((n : ℝ) + 1)) atTop atTop := by
    have hnot : ¬ Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) := by
      have h1 : ¬ Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ)) :=
        Real.not_summable_one_div_natCast
      intro hsum
      have h2 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ)) := by
        rw [← summable_nat_add_iff 1]
        simpa [Nat.cast_add, Nat.cast_one] using hsum
      exact h1 h2
    exact not_summable_iff_tendsto_nat_atTop_of_nonneg (fun n => by positivity) |>.mp hnot
  have hscaled : Tendsto (fun N : ℕ => (1 / C) * ∑ n ∈ Finset.range N, (1 : ℝ) / ((n : ℝ) + 1))
      atTop atTop :=
    Filter.Tendsto.const_mul_atTop (div_pos zero_lt_one hC_pos) hharm
  rw [Filter.tendsto_atTop_atTop] at hscaled ⊢
  intro b
  obtain ⟨N₀, hN₀⟩ := hscaled b
  refine ⟨K + N₀, fun N hN => ?_⟩
  have hsub : N₀ ≤ N - K := Nat.le_sub_of_add_le' hN
  have hsum_ge :
      (1 / C) * ∑ n ∈ Finset.range N₀, (1 : ℝ) / ((n : ℝ) + 1)
        ≤ ∑ k ∈ Finset.range N, α k := by
    calc (1 / C) * ∑ n ∈ Finset.range N₀, (1 : ℝ) / ((n : ℝ) + 1)
        = ∑ n ∈ Finset.range N₀, (1 / C) * (1 / ((n : ℝ) + 1)) := by rw [Finset.mul_sum]
      _ ≤ ∑ n ∈ Finset.range N₀, α (K + n) :=
          Finset.sum_le_sum (fun n _ => hterm n)
      _ ≤ ∑ n ∈ Finset.range (N - K), α (K + n) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hsub)
            (fun n _ _ => le_of_lt (hα.pos (K + n)))
      _ ≤ ∑ k ∈ Finset.range K, α k + ∑ n ∈ Finset.range (N - K), α (K + n) :=
          le_add_of_nonneg_left (Finset.sum_nonneg (fun k _ => le_of_lt (hα.pos k)))
      _ = ∑ k ∈ Finset.range (K + (N - K)), α k := (Finset.sum_range_add α K (N - K)).symm
      _ = ∑ k ∈ Finset.range N, α k := by
          rw [Nat.add_sub_of_le (le_trans (Nat.le_add_right K N₀) hN)]
  exact le_trans (hN₀ N₀ le_rfl) hsum_ge

/-- **Lemma 2.11 (ii)** (eventual upper bound form):
For `p ∈ (0, 1]` and every `ε > 0`, eventually `(α_k^p - α_{k+1}^p) / α_k ≤ ε`. -/
theorem rpow_diff_div_eventually_le (hα : StepsizeSeq α) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ((α k) ^ p - (α (k + 1)) ^ p) / α k ≤ ε := by
  obtain ⟨M, hM2, hM⟩ := hα.bdd_inv_diff
  have hkey : ∀ k, ((α k) ^ p - (α (k + 1)) ^ p) / α k ≤
      p * (α (k + 1)) ^ p * (1 / α (k + 1) - 1 / α k) := by
    intro k
    have hconc := rpow_sub_le_mul_sub hp0 hp1 (hα.pos k) (hα.pos (k + 1))
    have hdiv := div_le_div_of_nonneg_right hconc (le_of_lt (hα.pos k))
    have hne1 : α k ≠ 0 := hα.ne_zero k
    have hne2 : α (k + 1) ≠ 0 := hα.ne_zero (k + 1)
    have hrpow : (α (k + 1)) ^ (p - 1) = (α (k + 1)) ^ p / α (k + 1) := by
      rw [Real.rpow_sub (hα.pos (k + 1)), Real.rpow_one]
    have heq : p * (α (k + 1)) ^ (p - 1) * (α k - α (k + 1)) / α k =
        p * (α (k + 1)) ^ p * (1 / α (k + 1) - 1 / α k) := by
      rw [hrpow]; field_simp
    rwa [heq] at hdiv
  have hshift : Tendsto (fun k => α (k + 1)) atTop (𝓝 0) :=
    hα.tendsto_zero.comp (tendsto_add_atTop_nat 1)
  have hrpow0 : Tendsto (fun k => p * (α (k + 1)) ^ p * 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => (α (k + 1)) ^ p) atTop (𝓝 ((0 : ℝ) ^ p)) :=
      (Real.continuous_rpow_const (le_of_lt hp0)).continuousAt.tendsto.comp hshift
    rw [Real.zero_rpow (ne_of_gt hp0)] at h1
    simpa using (h1.const_mul p).mul_const (2 : ℝ)
  have hev_small : ∀ᶠ k in atTop, p * (α (k + 1)) ^ p * 2 ≤ ε :=
    hrpow0.eventually (Iic_mem_nhds hε)
  filter_upwards [hM, hev_small] with k hkM hks
  have hpos : 0 ≤ p * (α (k + 1)) ^ p :=
    mul_nonneg (le_of_lt hp0) (Real.rpow_nonneg (le_of_lt (hα.pos (k + 1))) p)
  calc ((α k) ^ p - (α (k + 1)) ^ p) / α k
      ≤ p * (α (k + 1)) ^ p * (1 / α (k + 1) - 1 / α k) := hkey k
    _ ≤ p * (α (k + 1)) ^ p * 2 := mul_le_mul_of_nonneg_left (le_trans hkM (le_of_lt hM2)) hpos
    _ ≤ ε := hks

/-- **Lemma 2.11 (ii)** (`limsup` form):
For `p ∈ (0, 1]`, `limsup_k (α_k^p - α_{k+1}^p) / α_k ≤ 0`. -/
theorem rpow_diff_div_limsup_le_zero (hα : StepsizeSeq α) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    limsup (fun k => ((α k) ^ p - (α (k + 1)) ^ p) / α k) atTop ≤ 0 := by
  -- First establish coboundedness: infinitely often α_{k+1} < α_k, so ratio > 0.
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop
      (fun k => ((α k) ^ p - (α (k + 1)) ^ p) / α k) := by
    refine ⟨0, fun a ha => ?_⟩
    by_contra hneg
    push Not at hneg
    rw [Filter.eventually_map, Filter.eventually_atTop] at ha
    obtain ⟨K, hK⟩ := ha
    have hnondec : ∀ n : ℕ, α K ≤ α (K + n) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hstep := hK (K + n) (Nat.le_add_right K n)
        have hlt : ((α (K + n)) ^ p - (α (K + n + 1)) ^ p) / α (K + n) < 0 :=
          lt_of_le_of_lt hstep hneg
        have hnum : (α (K + n)) ^ p - (α (K + n + 1)) ^ p < 0 := by
          have := (div_neg_iff.mp hlt)
          rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · linarith [hα.pos (K + n)]
          · exact h1
        have hpow : (α (K + n)) ^ p ≤ (α (K + n + 1)) ^ p := by linarith
        have hle : α (K + n) ≤ α (K + n + 1) := by
          by_contra hgt
          push Not at hgt
          have := Real.rpow_lt_rpow (le_of_lt (hα.pos (K + n + 1))) hgt hp0
          linarith
        rw [← Nat.add_assoc]
        exact le_trans ih hle
    have hposK : 0 < α K := hα.pos K
    have hev : ∀ᶠ n in atTop, α (K + n) < α K :=
      (hα.tendsto_zero.comp (by simpa [add_comm] using tendsto_add_atTop_nat K)).eventually
        (Iio_mem_nhds hposK)
    obtain ⟨n, hn⟩ := hev.exists
    linarith [hnondec n]
  apply le_of_forall_pos_le_add
  intro ε hε
  rw [zero_add]
  exact limsup_le_of_le hcobdd (hα.rpow_diff_div_eventually_le hp0 hp1 hε)

/-- **Lemma 2.11 (iii)**:
For every `p ∈ (0, 1]` and every `ε > 0` with `ε < 2 - p * limsup (1/α_{k+1} - 1/α_k)`,
eventually `(1 - α_k)^2 * (α_k^p / α_{k+1}^p) ≤ 1 - ε * α_k`. -/
theorem weighted_contraction (hα : StepsizeSeq α) {p ε : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (_hε0 : 0 < ε)
    (hε : ε < 2 - p * limsup (fun k => 1 / α (k + 1) - 1 / α k) atTop) :
    ∀ᶠ k in atTop, (1 - α k) ^ 2 * ((α k) ^ p / (α (k + 1)) ^ p) ≤ 1 - ε * α k := by
  set L := limsup (fun k => 1 / α (k + 1) - 1 / α k) atTop
  -- Choose μ > L such that ε < 2 - p * μ
  have hlt : L < (2 - ε) / p := (lt_div_iff₀' hp0).mpr (by linarith)
  obtain ⟨μ, hLμ, hμ_lt⟩ := exists_between hlt
  have hεμ : ε < 2 - p * μ := by
    have := (lt_div_iff₀' hp0).mp hμ_lt
    linarith
  have hev_μ : ∀ᶠ k in atTop, 1 / α (k + 1) - 1 / α k ≤ μ :=
    (eventually_lt_of_limsup_lt hLμ hα.inv_diff_isBoundedUnder).mono (fun _ => le_of_lt)
  have hgap : 0 < 2 - p * μ - ε := by linarith
  have hμ_nonneg : 0 ≤ μ := le_trans hα.inv_diff_limsup_nonneg (le_of_lt hLμ)
  -- Since α_k → 0, eventually (1 - 2 p μ + p μ α_k) * α_k ≤ 2 - p μ - ε
  have hquad_lim : Tendsto (fun k => (1 - 2 * p * μ + p * μ * α k) * α k) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => 1 - 2 * p * μ + p * μ * α k) atTop (𝓝 (1 - 2 * p * μ)) := by
      simpa using (tendsto_const_nhds.add ((hα.tendsto_zero).const_mul (p * μ)))
    simpa using h1.mul hα.tendsto_zero
  have hev_quad : ∀ᶠ k in atTop, (1 - 2 * p * μ + p * μ * α k) * α k ≤ 2 - p * μ - ε :=
    hquad_lim.eventually (Iic_mem_nhds hgap)
  filter_upwards [hev_μ, hev_quad] with k hkμ hkquad
  -- Step (2.7): α_k^p / α_{k+1}^p ≤ 1 + p * μ * α_k
  have hratio : (α k) ^ p / (α (k + 1)) ^ p ≤ 1 + p * μ * α k := by
    have hconc := rpow_sub_le_mul_sub hp0 hp1 (hα.pos k) (hα.pos (k + 1))
    have hpos_b : 0 < (α (k + 1)) ^ p := Real.rpow_pos_of_pos (hα.pos (k + 1)) p
    have hdiv := div_le_div_of_nonneg_right hconc (le_of_lt hpos_b)
    have hrpow : (α (k + 1)) ^ (p - 1) = (α (k + 1)) ^ p / α (k + 1) := by
      rw [Real.rpow_sub (hα.pos (k + 1)), Real.rpow_one]
    have hne1 : α k ≠ 0 := hα.ne_zero k
    have hne2 : α (k + 1) ≠ 0 := hα.ne_zero (k + 1)
    have hne3 : (α (k + 1)) ^ p ≠ 0 := ne_of_gt hpos_b
    have h1 : ((α k) ^ p - (α (k + 1)) ^ p) / (α (k + 1)) ^ p =
        (α k) ^ p / (α (k + 1)) ^ p - 1 := by field_simp
    have h2 : p * (α (k + 1)) ^ (p - 1) * (α k - α (k + 1)) / (α (k + 1)) ^ p =
        p * α k * (1 / α (k + 1) - 1 / α k) := by
      rw [hrpow]; field_simp
    rw [h1, h2] at hdiv
    have h3 : p * α k * (1 / α (k + 1) - 1 / α k) ≤ p * α k * μ :=
      mul_le_mul_of_nonneg_left hkμ (mul_nonneg (le_of_lt hp0) (le_of_lt (hα.pos k)))
    linarith
  have hmul : (1 - α k) ^ 2 * ((α k) ^ p / (α (k + 1)) ^ p) ≤
      (1 - α k) ^ 2 * (1 + p * μ * α k) :=
    mul_le_mul_of_nonneg_left hratio (sq_nonneg _)
  have hpoly : (1 - α k) ^ 2 * (1 + p * μ * α k) =
      1 - (2 - p * μ) * α k + ((1 - 2 * p * μ + p * μ * α k) * α k) * α k := by ring
  have hrem : ((1 - 2 * p * μ + p * μ * α k) * α k) * α k ≤ (2 - p * μ - ε) * α k :=
    mul_le_mul_of_nonneg_right hkquad (le_of_lt (hα.pos k))
  linarith

end StepsizeSeq

/-! ### Lemma 2.12 (Xu's scalar sequence lemma) -/

/-- **Lemma 2.12** (`lem:limitcontraction`):
Suppose eventually `ν_k ∈ [0, 1]`, `∑ ν_k = ∞`, `d_{k+1} ≤ (1 - ν_k) d_k + ν_k σ_k`, and
`∀ ε > 0, ∀ᶠ k, σ_k ≤ ε` (i.e., `limsup σ_k ≤ 0`). Then `∀ ε > 0, ∀ᶠ k, d_k ≤ ε`. -/
theorem limit_contraction {d σ ν : ℕ → ℝ}
    (hν : ∀ᶠ k in atTop, 0 ≤ ν k ∧ ν k ≤ 1)
    (hsum : Tendsto (fun N => ∑ k ∈ Finset.range N, ν k) atTop atTop)
    (hrec : ∀ᶠ k in atTop, d (k + 1) ≤ (1 - ν k) * d k + ν k * σ k)
    (hσ : ∀ ε > 0, ∀ᶠ k in atTop, σ k ≤ ε) :
    ∀ ε > 0, ∀ᶠ k in atTop, d k ≤ ε := by
  intro ε hε
  have hcomb := (hν.and hrec).and (hσ (ε / 2) (half_pos hε))
  rw [Filter.eventually_atTop] at hcomb
  obtain ⟨N, hN⟩ := hcomb
  -- Let u k := max 0 (d k - ε / 2) ≥ 0. For k ≥ N, u (k + 1) ≤ exp(-ν k) * u k.
  let u : ℕ → ℝ := fun k => max 0 (d k - ε / 2)
  have hu_nonneg : ∀ k, 0 ≤ u k := fun k => le_max_left 0 _
  have hu_step : ∀ k ≥ N, u (k + 1) ≤ Real.exp (-ν k) * u k := by
    intro k hk
    obtain ⟨⟨⟨hν0, hν1⟩, hdk⟩, hσk⟩ := hN k hk
    have h1 : d (k + 1) - ε / 2 ≤ (1 - ν k) * (d k - ε / 2) := by
      have hmul : ν k * σ k ≤ ν k * (ε / 2) := mul_le_mul_of_nonneg_left hσk hν0
      linarith
    have h2 : u (k + 1) ≤ (1 - ν k) * u k := by
      apply max_le
      · exact mul_nonneg (sub_nonneg.mpr hν1) (hu_nonneg k)
      · exact le_trans h1 (mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_nonneg.mpr hν1))
    have hexp : 1 - ν k ≤ Real.exp (-ν k) := by
      have := Real.add_one_le_exp (-ν k)
      linarith
    exact le_trans h2 (mul_le_mul_of_nonneg_right hexp (hu_nonneg k))
  have hu_ind : ∀ n : ℕ, u (N + n) ≤ Real.exp (- ∑ j ∈ Finset.range n, ν (N + j)) * u N := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep := hu_step (N + n) (Nat.le_add_right N n)
      calc u (N + n + 1)
          ≤ Real.exp (-ν (N + n)) * u (N + n) := hstep
        _ ≤ Real.exp (-ν (N + n)) * (Real.exp (- ∑ j ∈ Finset.range n, ν (N + j)) * u N) :=
            mul_le_mul_of_nonneg_left ih (le_of_lt (Real.exp_pos _))
        _ = Real.exp (-(∑ j ∈ Finset.range n, ν (N + j) + ν (N + n))) * u N := by
            rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
        _ = Real.exp (- ∑ j ∈ Finset.range (n + 1), ν (N + j)) * u N := by
            rw [Finset.sum_range_succ]
  -- Show ∑_{j < n} ν (N + j) → ∞
  have hsum_shift : Tendsto (fun n => ∑ j ∈ Finset.range n, ν (N + j)) atTop atTop := by
    have h1 : Tendsto (fun n => ∑ k ∈ Finset.range (N + n), ν k) atTop atTop :=
      hsum.comp (by simpa [add_comm] using tendsto_add_atTop_nat N)
    have h2 : ∀ n, ∑ j ∈ Finset.range n, ν (N + j) =
        (∑ k ∈ Finset.range (N + n), ν k) - ∑ k ∈ Finset.range N, ν k := by
      intro n
      have := Finset.sum_range_add ν N n
      linarith
    simp_rw [h2]
    exact Filter.Tendsto.atTop_add h1 tendsto_const_nhds
  have hexp_zero : Tendsto (fun n => Real.exp (- ∑ j ∈ Finset.range n, ν (N + j)) * u N)
      atTop (𝓝 0) := by
    have hneg : Tendsto (fun n => - ∑ j ∈ Finset.range n, ν (N + j)) atTop atBot :=
      Filter.tendsto_neg_atTop_atBot.comp hsum_shift
    have he0 : Tendsto (fun n => Real.exp (- ∑ j ∈ Finset.range n, ν (N + j))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hneg
    simpa using he0.mul_const (u N)
  have hev_n : ∀ᶠ n in atTop, Real.exp (- ∑ j ∈ Finset.range n, ν (N + j)) * u N ≤ ε / 2 :=
    hexp_zero.eventually (Iic_mem_nhds (half_pos hε))
  rw [Filter.eventually_atTop] at hev_n ⊢
  obtain ⟨M, hM⟩ := hev_n
  refine ⟨N + M, fun k hk => ?_⟩
  have hk_eq : k = N + (k - N) := (Nat.add_sub_of_le (le_trans (Nat.le_add_right N M) hk)).symm
  have hkn : M ≤ k - N := Nat.le_sub_of_add_le' hk
  have hu_le : u k ≤ ε / 2 := by
    rw [hk_eq]
    exact le_trans (hu_ind (k - N)) (hM (k - N) hkn)
  have hd_le : d k - ε / 2 ≤ ε / 2 := le_trans (le_max_right _ _) hu_le
  linarith

/-- Nonnegative corollary of Lemma 2.12: if additionally `d_k ≥ 0`, then `d_k → 0`. -/
theorem limit_contraction_tendsto_zero {d σ ν : ℕ → ℝ}
    (hd : ∀ᶠ k in atTop, 0 ≤ d k)
    (hν : ∀ᶠ k in atTop, 0 ≤ ν k ∧ ν k ≤ 1)
    (hsum : Tendsto (fun N => ∑ k ∈ Finset.range N, ν k) atTop atTop)
    (hrec : ∀ᶠ k in atTop, d (k + 1) ≤ (1 - ν k) * d k + ν k * σ k)
    (hσ : ∀ ε > 0, ∀ᶠ k in atTop, σ k ≤ ε) :
    Tendsto d atTop (𝓝 0) := by
  have hle := limit_contraction hν hsum hrec hσ
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcomb := hd.and (hle (ε / 2) (half_pos hε))
  rw [Filter.eventually_atTop] at hcomb
  obtain ⟨N, hN⟩ := hcomb
  refine ⟨N, fun k hk => ?_⟩
  obtain ⟨hd0, hdε⟩ := hN k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hd0]
  linarith

/-- `limsup` form of Lemma 2.12. -/
theorem limit_contraction_limsup_le_zero {d σ ν : ℕ → ℝ}
    (hd_cobdd : IsCoboundedUnder (· ≤ ·) atTop d)
    (hν : ∀ᶠ k in atTop, 0 ≤ ν k ∧ ν k ≤ 1)
    (hsum : Tendsto (fun N => ∑ k ∈ Finset.range N, ν k) atTop atTop)
    (hrec : ∀ᶠ k in atTop, d (k + 1) ≤ (1 - ν k) * d k + ν k * σ k)
    (hσ : ∀ ε > 0, ∀ᶠ k in atTop, σ k ≤ ε) :
    limsup d atTop ≤ 0 := by
  have hle := limit_contraction hν hsum hrec hσ
  apply le_of_forall_pos_le_add
  intro ε hε
  rw [zero_add]
  exact limsup_le_of_le hd_cobdd (hle ε hε)

/-! ### Lemma 2.13 (Nonlinear order recursion) and Remark 2.14 (Tightness) -/

/-- Helper: if a sequence `w : ℕ → ℝ` is not bounded above, then for every `R` and `N`,
there is an index `k ≥ N` with `w k ≤ w (k + 1)` and `R < w (k + 1)`. -/
private lemma exists_rising_above_of_unbounded {w : ℕ → ℝ}
    (hunbdd : ¬ ∃ B : ℝ, ∀ k, w k ≤ B) (R : ℝ) (N : ℕ) :
    ∃ k ≥ N, w k ≤ w (k + 1) ∧ R < w (k + 1) := by
  classical
  have hne : (Finset.range (N + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
  set B := max R ((Finset.range (N + 1)).sup' hne w)
  have hex : ∃ m : ℕ, B < w m := by
    by_contra hnot
    push Not at hnot
    exact hunbdd ⟨B, hnot⟩
  set m := Nat.find hex
  have hm_gt : B < w m := Nat.find_spec hex
  have hm_not_le : ¬ m ≤ N := by
    intro hle
    have hmem : m ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
    have h1 : w m ≤ (Finset.range (N + 1)).sup' hne w := Finset.le_sup' w hmem
    have h2 : w m ≤ B := le_trans h1 (le_max_right _ _)
    linarith
  have hm_pos : 0 < m := by omega
  set k := m - 1
  have hk_eq : k + 1 = m := Nat.sub_add_cancel hm_pos
  have hk_ge : N ≤ k := by omega
  have hk_le : w k ≤ B := by
    have hlt : k < m := by omega
    exact not_lt.mp (Nat.find_min hex hlt)
  refine ⟨k, hk_ge, ?_, ?_⟩
  · rw [hk_eq]; linarith
  · rw [hk_eq]; exact lt_of_le_of_lt (le_max_left _ _) hm_gt

/-- **Lemma 2.13** (`lem:orderrec`, eventual upper bound form):
If `β_k ≥ 0`, `(α_k)` satisfies Assumption 2.10, `M > 0`, `τ ∈ (0, 1]`, `λ ≥ 0`, and
`β_{k+1} ≤ α_k M + β_k (1 - τ β_k^λ)` for all `k`, then with `p = 1 / (1 + λ)` and
`ℓ = (M / τ)^p`, we have `∀ ε > 0, ∀ᶠ k, β_k / α_k^p ≤ ℓ + ε`. -/
theorem order_recursion_eventually_le {α β : ℕ → ℝ} {M τ lam : ℝ}
    (hβ : ∀ k, 0 ≤ β k) (hα : StepsizeSeq α)
    (hM : 0 < M) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hlam : 0 ≤ lam)
    (hrec : ∀ k, β (k + 1) ≤ α k * M + β k * (1 - τ * (β k) ^ lam)) :
    ∀ ε > 0, ∀ᶠ k in atTop,
      β k / (α k) ^ (1 / (1 + lam)) ≤ (M / τ) ^ (1 / (1 + lam)) + ε := by
  set p := 1 / (1 + lam)
  set l := (M / τ) ^ p
  have h1lam : 0 < 1 + lam := by linarith
  have hp0 : 0 < p := div_pos zero_lt_one h1lam
  have hp1 : p ≤ 1 := (div_le_one h1lam).mpr (by linarith)
  have hp_mul : p * (1 + lam) = 1 := one_div_mul_cancel (ne_of_gt h1lam)
  have hl_pos : 0 < l := Real.rpow_pos_of_pos (div_pos hM hτ0) p
  have hM_eq : M = τ * l ^ (1 + lam) := by
    have h1 : l ^ (1 + lam) = M / τ := by
      simp only [l]
      rw [← Real.rpow_mul (le_of_lt (div_pos hM hτ0)), hp_mul, Real.rpow_one]
    rw [h1, mul_div_cancel₀ _ (ne_of_gt hτ0)]
  -- Define shifted ratio w k := β (k + 1) / (α k)^p
  let w : ℕ → ℝ := fun k => β (k + 1) / (α k) ^ p
  have hw_nonneg : ∀ k, 0 ≤ w k := fun k =>
    div_nonneg (hβ (k + 1)) (le_of_lt (Real.rpow_pos_of_pos (hα.pos k) p))
  -- Core inequality (2.8)/(2.9) for w:
  have hw_raw : ∀ k, (α (k + 1)) ^ p * w (k + 1) ≤
      α (k + 1) * τ * l ^ (1 + lam) + (α k) ^ p * w k - τ * α k * (w k) ^ (1 + lam) := by
    intro k
    have hstep := hrec (k + 1)
    have hβ1 : β (k + 1) = (α k) ^ p * w k := by
      simp only [w]
      rw [mul_div_cancel₀ _ (ne_of_gt (Real.rpow_pos_of_pos (hα.pos k) p))]
    have hβ2 : β (k + 2) = (α (k + 1)) ^ p * w (k + 1) := by
      simp only [w]
      rw [mul_div_cancel₀ _ (ne_of_gt (Real.rpow_pos_of_pos (hα.pos (k + 1)) p))]
    have hpow_term : β (k + 1) * (τ * (β (k + 1)) ^ lam) = τ * α k * (w k) ^ (1 + lam) := by
      have h1 : β (k + 1) * (β (k + 1)) ^ lam = (β (k + 1)) ^ (1 + lam) := by
        rw [Real.rpow_add' (hβ (k + 1)) (ne_of_gt h1lam), Real.rpow_one]
      have h2 : (β (k + 1)) ^ (1 + lam) = α k * (w k) ^ (1 + lam) := by
        rw [hβ1, Real.mul_rpow (le_of_lt (Real.rpow_pos_of_pos (hα.pos k) p)) (hw_nonneg k),
          ← Real.rpow_mul (le_of_lt (hα.pos k)), hp_mul, Real.rpow_one]
      calc β (k + 1) * (τ * (β (k + 1)) ^ lam)
          = τ * (β (k + 1) * (β (k + 1)) ^ lam) := by ring
        _ = τ * (α k * (w k) ^ (1 + lam)) := by rw [h1, h2]
        _ = τ * α k * (w k) ^ (1 + lam) := by ring
    rw [hβ2, hM_eq] at hstep
    calc (α (k + 1)) ^ p * w (k + 1)
        ≤ α (k + 1) * (τ * l ^ (1 + lam)) + β (k + 1) * (1 - τ * (β (k + 1)) ^ lam) := hstep
      _ = α (k + 1) * τ * l ^ (1 + lam) + β (k + 1) - β (k + 1) * (τ * (β (k + 1)) ^ lam) := by
          ring
      _ = α (k + 1) * τ * l ^ (1 + lam) + (α k) ^ p * w k - τ * α k * (w k) ^ (1 + lam) := by
          rw [hpow_term, hβ1]
  -- Divided inequality (step:orderrec1):
  have hw_diff : ∀ k, (w (k + 1) - w k) / (τ * (α (k + 1)) ^ (1 - p)) ≤
      w k * (((α k) ^ p - (α (k + 1)) ^ p) / (τ * α (k + 1))) +
        l ^ (1 + lam) - (α k / α (k + 1)) * (w k) ^ (1 + lam) := by
    intro k
    have hpos1 : 0 < τ * α (k + 1) := mul_pos hτ0 (hα.pos (k + 1))
    have hsub : (α (k + 1)) ^ p * (w (k + 1) - w k) ≤
        w k * ((α k) ^ p - (α (k + 1)) ^ p) +
          α (k + 1) * τ * l ^ (1 + lam) - τ * α k * (w k) ^ (1 + lam) := by
      linarith [hw_raw k]
    have hdiv := div_le_div_of_nonneg_right hsub (le_of_lt hpos1)
    have hlhs : (α (k + 1)) ^ p * (w (k + 1) - w k) / (τ * α (k + 1)) =
        (w (k + 1) - w k) / (τ * (α (k + 1)) ^ (1 - p)) := by
      have ha1 : α (k + 1) = (α (k + 1)) ^ p * (α (k + 1)) ^ (1 - p) := by
        rw [← Real.rpow_add (hα.pos (k + 1)), add_sub_cancel, Real.rpow_one]
      have hpne : (α (k + 1)) ^ p ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (hα.pos (k + 1)) p)
      have h1pne : (α (k + 1)) ^ (1 - p) ≠ 0 :=
        ne_of_gt (Real.rpow_pos_of_pos (hα.pos (k + 1)) (1 - p))
      have hτne : τ ≠ 0 := ne_of_gt hτ0
      conv_lhs => rhs; rw [ha1]
      field_simp
    have hrhs : (w k * ((α k) ^ p - (α (k + 1)) ^ p) +
          α (k + 1) * τ * l ^ (1 + lam) - τ * α k * (w k) ^ (1 + lam)) / (τ * α (k + 1)) =
        w k * (((α k) ^ p - (α (k + 1)) ^ p) / (τ * α (k + 1))) +
          l ^ (1 + lam) - (α k / α (k + 1)) * (w k) ^ (1 + lam) := by
      have hne : α (k + 1) ≠ 0 := hα.ne_zero (k + 1)
      have hτne : τ ≠ 0 := ne_of_gt hτ0
      field_simp
    rwa [hlhs, hrhs] at hdiv
  -- Step 1: Prove that w is bounded above.
  have hw_bdd : ∃ W : ℝ, ∀ k, w k ≤ W := by
    by_contra hunbdd
    -- Eventually α k / α (k + 1) ∈ [1/2, 2], (α k / α (k + 1))^p ≤ 2,
    -- and ((α k)^p - (α (k + 1))^p) / α k ≤ τ / 2.
    have hev1 : ∀ᶠ k in atTop, (1 / 2 : ℝ) ≤ α k / α (k + 1) ∧ α k / α (k + 1) ≤ 2 := by
      have hlow : ∀ᶠ k in atTop, (1 / 2 : ℝ) < α k / α (k + 1) :=
        hα.tendsto_ratio.eventually (Ioi_mem_nhds (by norm_num))
      have hhi : ∀ᶠ k in atTop, α k / α (k + 1) < 2 :=
        hα.tendsto_ratio.eventually (Iio_mem_nhds (by norm_num))
      filter_upwards [hlow, hhi] with k h1 h2 using ⟨le_of_lt h1, le_of_lt h2⟩
    have hev2 : ∀ᶠ k in atTop, ((α k) ^ p - (α (k + 1)) ^ p) / α k ≤ τ / 2 :=
      hα.rpow_diff_div_eventually_le hp0 hp1 (half_pos hτ0)
    have hcomb := hev1.and hev2
    rw [Filter.eventually_atTop] at hcomb
    obtain ⟨N, hN⟩ := hcomb
    set R := τ * l ^ (1 + lam) + 2 * max 1 (4 * l ^ (1 + lam) + 2)
    obtain ⟨k, hkN, hrise, hgtR⟩ := exists_rising_above_of_unbounded hunbdd R N
    obtain ⟨⟨hrat_lo, hrat_hi⟩, hdiff_le⟩ := hN k hkN
    -- Bound w (k + 1) in terms of w k from hw_raw:
    have hwk_bound : w (k + 1) ≤ τ * l ^ (1 + lam) + 2 * w k := by
      have hraw := hw_raw k
      have hdrop : (α (k + 1)) ^ p * w (k + 1) ≤
          α (k + 1) * τ * l ^ (1 + lam) + (α k) ^ p * w k := by
        have hnn : 0 ≤ τ * α k * (w k) ^ (1 + lam) :=
          mul_nonneg (mul_nonneg (le_of_lt hτ0) (le_of_lt (hα.pos k)))
            (Real.rpow_nonneg (hw_nonneg k) _)
        linarith
      have hdiv := div_le_div_of_nonneg_right hdrop
        (le_of_lt (Real.rpow_pos_of_pos (hα.pos (k + 1)) p))
      have ha1p : α (k + 1) / (α (k + 1)) ^ p = (α (k + 1)) ^ (1 - p) := by
        rw [Real.rpow_sub (hα.pos (k + 1)), Real.rpow_one]
      have ha1p_le : (α (k + 1)) ^ (1 - p) ≤ 1 :=
        Real.rpow_le_one (le_of_lt (hα.pos (k + 1))) (hα.le_one (k + 1)) (sub_nonneg.mpr hp1)
      have hratp_le : (α k) ^ p / (α (k + 1)) ^ p ≤ 2 := by
        rw [← Real.div_rpow (le_of_lt (hα.pos k)) (le_of_lt (hα.pos (k + 1))) p]
        calc (α k / α (k + 1)) ^ p
            ≤ (2 : ℝ) ^ p :=
              Real.rpow_le_rpow (div_nonneg (le_of_lt (hα.pos k)) (le_of_lt (hα.pos (k + 1))))
                hrat_hi (le_of_lt hp0)
          _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp1
          _ = 2 := Real.rpow_one 2
      have hpos_b : (α (k + 1)) ^ p ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (hα.pos (k + 1)) p)
      have hlhs_eq : (α (k + 1)) ^ p * w (k + 1) / (α (k + 1)) ^ p = w (k + 1) := by field_simp
      have hrhs_eq : (α (k + 1) * τ * l ^ (1 + lam) + (α k) ^ p * w k) / (α (k + 1)) ^ p =
          (α (k + 1) / (α (k + 1)) ^ p) * (τ * l ^ (1 + lam)) +
            ((α k) ^ p / (α (k + 1)) ^ p) * w k := by ring
      rw [hlhs_eq, hrhs_eq, ha1p] at hdiv
      have hterm1 : (α (k + 1)) ^ (1 - p) * (τ * l ^ (1 + lam)) ≤ τ * l ^ (1 + lam) := by
        have hnn : 0 ≤ τ * l ^ (1 + lam) :=
          mul_nonneg (le_of_lt hτ0) (le_of_lt (Real.rpow_pos_of_pos hl_pos _))
        nlinarith
      have hterm2 : ((α k) ^ p / (α (k + 1)) ^ p) * w k ≤ 2 * w k :=
        mul_le_mul_of_nonneg_right hratp_le (hw_nonneg k)
      linarith
    have hwk_big : max 1 (4 * l ^ (1 + lam) + 2) < w k := by
      simp only [R] at hgtR
      linarith
    have hwk_ge1 : 1 ≤ w k := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hwk_big)
    have hwk_ge4 : 4 * l ^ (1 + lam) + 2 ≤ w k :=
      le_of_lt (lt_of_le_of_lt (le_max_right _ _) hwk_big)
    -- Apply hw_diff at k with w (k + 1) - w k ≥ 0:
    have hd_nonneg : 0 ≤ (w (k + 1) - w k) / (τ * (α (k + 1)) ^ (1 - p)) :=
      div_nonneg (sub_nonneg.mpr hrise)
        (mul_nonneg (le_of_lt hτ0) (le_of_lt (Real.rpow_pos_of_pos (hα.pos (k + 1)) _)))
    have hdiff_k := le_trans hd_nonneg (hw_diff k)
    -- Factor out (α k / α (k + 1)) * w k:
    have hpow_split : (w k) ^ (1 + lam) = w k * (w k) ^ lam := by
      rw [Real.rpow_add (lt_of_lt_of_le zero_lt_one hwk_ge1), Real.rpow_one]
    have hfactor : w k * (((α k) ^ p - (α (k + 1)) ^ p) / (τ * α (k + 1))) -
        (α k / α (k + 1)) * (w k) ^ (1 + lam) =
        -(α k / α (k + 1)) * w k *
          ((w k) ^ lam - ((α k) ^ p - (α (k + 1)) ^ p) / (τ * α k)) := by
      rw [hpow_split]
      have h1 : α k ≠ 0 := hα.ne_zero k
      have h2 : α (k + 1) ≠ 0 := hα.ne_zero (k + 1)
      have h3 : τ ≠ 0 := ne_of_gt hτ0
      field_simp; ring
    have hwk_lam_ge1 : 1 ≤ (w k) ^ lam := Real.one_le_rpow hwk_ge1 hlam
    have hdiff_div_τ : ((α k) ^ p - (α (k + 1)) ^ p) / (τ * α k) ≤ 1 / 2 := by
      have h1 : ((α k) ^ p - (α (k + 1)) ^ p) / (τ * α k) =
          (((α k) ^ p - (α (k + 1)) ^ p) / α k) / τ := by ring
      rw [h1, div_le_iff₀ hτ0]
      linarith
    have hbrack : (1 / 2 : ℝ) ≤ (w k) ^ lam - ((α k) ^ p - (α (k + 1)) ^ p) / (τ * α k) := by
      linarith
    have hprod_ge : (1 / 2 : ℝ) * (4 * l ^ (1 + lam) + 2) * (1 / 2) ≤
        (α k / α (k + 1)) * w k *
          ((w k) ^ lam - ((α k) ^ p - (α (k + 1)) ^ p) / (τ * α k)) := by
      have hposA : 0 ≤ (1 / 2 : ℝ) * (4 * l ^ (1 + lam) + 2) := by
        have := Real.rpow_pos_of_pos hl_pos (1 + lam); linarith
      have hA : (1 / 2 : ℝ) * (4 * l ^ (1 + lam) + 2) ≤ (α k / α (k + 1)) * w k :=
        mul_le_mul hrat_lo hwk_ge4 (by linarith) (div_nonneg (le_of_lt (hα.pos k)) (le_of_lt (hα.pos (k + 1))))
      exact mul_le_mul hA hbrack (by norm_num) (le_trans hposA hA)
    linarith
  obtain ⟨W, hW⟩ := hw_bdd
  have hW_nonneg : 0 ≤ W := le_trans (hw_nonneg 0) (hW 0)
  -- Step 2: Apply convexity of t ↦ t^(1 + λ) and Lemma 2.12 to d_k = w k - l.
  set c := τ * (1 + lam) * l ^ lam
  have hc_pos : 0 < c :=
    mul_pos (mul_pos hτ0 h1lam) (Real.rpow_pos_of_pos hl_pos lam)
  let ν : ℕ → ℝ := fun k => c * (α (k + 1)) ^ (1 - p)
  let err : ℕ → ℝ := fun k =>
    (((α k) ^ p - (α (k + 1)) ^ p) / (τ * α (k + 1)) +
      (1 - α k / α (k + 1)) * (w k) ^ lam)
  let σ : ℕ → ℝ := fun k => (τ * w k * err k) / c
  have hw_rec : ∀ k, (w (k + 1) - l) ≤ (1 - ν k) * (w k - l) + ν k * σ k := by
    intro k
    have hconv := rpow_one_add_sub_le hlam (hw_nonneg k) hl_pos
    have hpow_split : (w k) ^ (1 + lam) = w k * (w k) ^ lam := by
      by_cases hw0 : w k = 0
      · rw [hw0, zero_mul, Real.zero_rpow (ne_of_gt h1lam)]
      · rw [Real.rpow_add (lt_of_le_of_ne (hw_nonneg k) (Ne.symm hw0)), Real.rpow_one]
    have hstep1 : (w (k + 1) - w k) / (τ * (α (k + 1)) ^ (1 - p)) ≤
        (1 + lam) * l ^ lam * (l - w k) + w k * err k := by
      have h1 := hw_diff k
      have h2 : l ^ (1 + lam) - (α k / α (k + 1)) * (w k) ^ (1 + lam) =
          (l ^ (1 + lam) - (w k) ^ (1 + lam)) + (1 - α k / α (k + 1)) * (w k) ^ (1 + lam) := by
        ring
      have h3 : (1 - α k / α (k + 1)) * (w k) ^ (1 + lam) =
          w k * ((1 - α k / α (k + 1)) * (w k) ^ lam) := by
        rw [hpow_split]; ring
      simp only [err]
      linarith
    have hmul_pos : 0 < τ * (α (k + 1)) ^ (1 - p) :=
      mul_pos hτ0 (Real.rpow_pos_of_pos (hα.pos (k + 1)) (1 - p))
    have hstep2 := (div_le_iff₀ hmul_pos).mp hstep1
    have hν_eq : ν k = τ * (α (k + 1)) ^ (1 - p) * ((1 + lam) * l ^ lam) := by
      simp only [ν, c]; ring
    have hνσ_eq : ν k * σ k = τ * (α (k + 1)) ^ (1 - p) * (w k * err k) := by
      simp only [ν, σ]
      have hcne : c ≠ 0 := ne_of_gt hc_pos
      field_simp
    rw [mul_add] at hstep2
    have hrew : (1 + lam) * l ^ lam * (l - w k) * (τ * (α (k + 1)) ^ (1 - p)) =
        -(ν k * (w k - l)) := by
      rw [hν_eq]; ring
    have hrew2 : w k * err k * (τ * (α (k + 1)) ^ (1 - p)) = ν k * σ k := by
      rw [hνσ_eq]; ring
    linarith
  -- Verify ν_k ∈ [0, 1] eventually:
  have hν_bounds : ∀ᶠ k in atTop, 0 ≤ ν k ∧ ν k ≤ 1 := by
    by_cases hlam0 : lam = 0
    · apply Filter.Eventually.of_forall
      intro k
      have hp_eq1 : p = 1 := by simp [p, hlam0]
      have hc_eq : c = τ := by simp [c, hlam0]
      have hν_eq : ν k = τ := by simp [ν, hp_eq1, hc_eq]
      rw [hν_eq]
      exact ⟨le_of_lt hτ0, hτ1⟩
    · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam (Ne.symm hlam0)
      have h1mp_pos : 0 < 1 - p := by
        simp only [p]
        rw [sub_pos, div_lt_one h1lam]
        linarith
      have hν_zero : Tendsto ν atTop (𝓝 0) := by
        have hshift : Tendsto (fun k => α (k + 1)) atTop (𝓝 0) :=
          hα.tendsto_zero.comp (tendsto_add_atTop_nat 1)
        have h1 : Tendsto (fun k => (α (k + 1)) ^ (1 - p)) atTop (𝓝 ((0 : ℝ) ^ (1 - p))) :=
          (Real.continuous_rpow_const (le_of_lt h1mp_pos)).continuousAt.tendsto.comp hshift
        rw [Real.zero_rpow (ne_of_gt h1mp_pos)] at h1
        simpa [ν] using h1.const_mul c
      have hev_le1 : ∀ᶠ k in atTop, ν k ≤ 1 := hν_zero.eventually (Iic_mem_nhds zero_lt_one)
      filter_upwards [hev_le1] with k hk
      exact ⟨mul_nonneg (le_of_lt hc_pos) (Real.rpow_nonneg (le_of_lt (hα.pos (k + 1))) _), hk⟩
  -- Verify ∑ ν_k = ∞:
  have hν_sum : Tendsto (fun N => ∑ k ∈ Finset.range N, ν k) atTop atTop := by
    have hge : ∀ k, c * α (k + 1) ≤ ν k := by
      intro k
      have hle : α (k + 1) ≤ (α (k + 1)) ^ (1 - p) := by
        calc α (k + 1)
            = (α (k + 1)) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (α (k + 1)) ^ (1 - p) :=
              Real.rpow_le_rpow_of_exponent_ge (hα.pos (k + 1)) (hα.le_one (k + 1)) (by linarith)
      exact mul_le_mul_of_nonneg_left hle (le_of_lt hc_pos)
    have hsum_shift : Tendsto (fun N => ∑ k ∈ Finset.range N, α (k + 1)) atTop atTop := by
      have h1 := hα.sum_tendsto_atTop.comp (tendsto_add_atTop_nat 1)
      have heq : ∀ N, ∑ k ∈ Finset.range N, α (k + 1) =
          (∑ k ∈ Finset.range (N + 1), α k) - α 0 := by
        intro N
        rw [Finset.sum_range_succ']
        ring
      simp_rw [heq]
      exact Filter.Tendsto.atTop_add h1 tendsto_const_nhds
    have hscaled := Filter.Tendsto.const_mul_atTop hc_pos hsum_shift
    refine tendsto_atTop_mono (fun N => ?_) hscaled
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun k _ => hge k)
  -- Verify ∀ ε > 0, ∀ᶠ k, σ k ≤ ε:
  have hσ_le : ∀ ε > 0, ∀ᶠ k in atTop, σ k ≤ ε := by
    intro ε hε
    by_cases hW0 : W = 0
    · apply Filter.Eventually.of_forall
      intro k
      have hw0 : w k = 0 := le_antisymm (hW0 ▸ hW k) (hw_nonneg k)
      simp only [σ, hw0, mul_zero, zero_mul, zero_div]
      exact le_of_lt hε
    · have hW_pos : 0 < W := lt_of_le_of_ne hW_nonneg (Ne.symm hW0)
      set δ := (c * ε) / (2 * τ * W)
      have hδ_pos : 0 < δ := div_pos (mul_pos hc_pos hε) (mul_pos (mul_pos two_pos hτ0) hW_pos)
      -- First term of err: ((α k)^p - (α (k+1))^p) / (τ * α (k+1)) ≤ δ eventually
      have hterm1 : ∀ᶠ k in atTop, ((α k) ^ p - (α (k + 1)) ^ p) / (τ * α (k + 1)) ≤ δ := by
        have h1 : ∀ᶠ k in atTop, α k / α (k + 1) ≤ 2 :=
          hα.tendsto_ratio.eventually (Iic_mem_nhds (by norm_num))
        have h2 : ∀ᶠ k in atTop, ((α k) ^ p - (α (k + 1)) ^ p) / α k ≤ (τ * δ) / 2 :=
          hα.rpow_diff_div_eventually_le hp0 hp1 (half_pos (mul_pos hτ0 hδ_pos))
        filter_upwards [h1, h2] with k hk1 hk2
        have hrew : ((α k) ^ p - (α (k + 1)) ^ p) / (τ * α (k + 1)) =
            (α k / α (k + 1)) * ((((α k) ^ p - (α (k + 1)) ^ p) / α k) / τ) := by
          have hne1 : α k ≠ 0 := hα.ne_zero k
          have hne2 : α (k + 1) ≠ 0 := hα.ne_zero (k + 1)
          have hne3 : τ ≠ 0 := ne_of_gt hτ0
          field_simp
        rw [hrew]
        have hle_div : (((α k) ^ p - (α (k + 1)) ^ p) / α k) / τ ≤ δ / 2 := by
          rw [div_le_iff₀ hτ0]; linarith
        by_cases hsign : 0 ≤ (((α k) ^ p - (α (k + 1)) ^ p) / α k) / τ
        · calc (α k / α (k + 1)) * ((((α k) ^ p - (α (k + 1)) ^ p) / α k) / τ)
              ≤ 2 * (δ / 2) := mul_le_mul hk1 hle_div hsign (by norm_num)
            _ = δ := by ring
        · push Not at hsign
          have hneg : (α k / α (k + 1)) * ((((α k) ^ p - (α (k + 1)) ^ p) / α k) / τ) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos
              (div_nonneg (le_of_lt (hα.pos k)) (le_of_lt (hα.pos (k + 1)))) (le_of_lt hsign)
          linarith
      -- Second term of err: (1 - α k / α (k + 1)) * (w k)^lam ≤ δ eventually
      have hterm2 : ∀ᶠ k in atTop, (1 - α k / α (k + 1)) * (w k) ^ lam ≤ δ := by
        have hWlam_pos : 0 < W ^ lam := Real.rpow_pos_of_pos hW_pos lam
        have hlim : Tendsto (fun k => |1 - α k / α (k + 1)| * W ^ lam) atTop (𝓝 0) := by
          have h1 : Tendsto (fun k => 1 - α k / α (k + 1)) atTop (𝓝 0) := by
            simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hα.tendsto_ratio
          have h2 : Tendsto (fun k => |1 - α k / α (k + 1)|) atTop (𝓝 0) := by
            simpa using h1.abs
          simpa using h2.mul_const (W ^ lam)
        have hev : ∀ᶠ k in atTop, |1 - α k / α (k + 1)| * W ^ lam ≤ δ :=
          hlim.eventually (Iic_mem_nhds hδ_pos)
        filter_upwards [hev] with k hk
        have hwlam_le : (w k) ^ lam ≤ W ^ lam :=
          Real.rpow_le_rpow (hw_nonneg k) (hW k) hlam
        calc (1 - α k / α (k + 1)) * (w k) ^ lam
            ≤ |1 - α k / α (k + 1)| * (w k) ^ lam :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (hw_nonneg k) lam)
          _ ≤ |1 - α k / α (k + 1)| * W ^ lam :=
              mul_le_mul_of_nonneg_left hwlam_le (abs_nonneg _)
          _ ≤ δ := hk
      filter_upwards [hterm1, hterm2] with k hk1 hk2
      have herr_le : err k ≤ 2 * δ := by simp only [err]; linarith
      have hnum_le : τ * w k * err k ≤ c * ε := by
        by_cases herr0 : 0 ≤ err k
        · calc τ * w k * err k
              ≤ τ * W * (2 * δ) := by
                have h1 : τ * w k ≤ τ * W := mul_le_mul_of_nonneg_left (hW k) (le_of_lt hτ0)
                exact mul_le_mul h1 herr_le herr0 (mul_nonneg (le_of_lt hτ0) hW_nonneg)
            _ = c * ε := by
                simp only [δ]
                have hne : 2 * τ * W ≠ 0 := ne_of_gt (mul_pos (mul_pos two_pos hτ0) hW_pos)
                field_simp
        · push Not at herr0
          have hneg : τ * w k * err k ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos
              (mul_nonneg (le_of_lt hτ0) (hw_nonneg k)) (le_of_lt herr0)
          linarith [mul_pos hc_pos hε]
      exact (div_le_iff₀ hc_pos).mpr (by linarith)
  -- Apply Lemma 2.12 to d_k = w k - l!
  have hw_lim : ∀ ε > 0, ∀ᶠ k in atTop, w k - l ≤ ε :=
    limit_contraction hν_bounds hν_sum (Filter.Eventually.of_forall hw_rec) hσ_le
  -- Step 3: Convert w k = β (k + 1) / (α k)^p to β (k + 1) / (α (k + 1))^p
  intro ε hε
  have hrat_p : Tendsto (fun k => (α k / α (k + 1)) ^ p) atTop (𝓝 1) := by
    have h1 := (Real.continuous_rpow_const (le_of_lt hp0)).continuousAt.tendsto.comp hα.tendsto_ratio
    simpa [Function.comp_def] using h1
  set δ₁ := min (ε / 2) 1
  have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hε) zero_lt_one
  have h1 : ∀ᶠ k in atTop, w k ≤ l + ε / 4 := by
    filter_upwards [hw_lim (ε / 4) (by linarith)] with k hk using by linarith
  have h2 : ∀ᶠ k in atTop, (α k / α (k + 1)) ^ p ≤ 1 + ε / (4 * (l + ε / 4)) := by
    have hpos_d : 0 < ε / (4 * (l + ε / 4)) := div_pos hε (by linarith)
    exact hrat_p.eventually (Iic_mem_nhds (by linarith))
  have hshift_bound : ∀ᶠ k in atTop, β (k + 1) / (α (k + 1)) ^ p ≤ l + ε := by
    filter_upwards [h1, h2] with k hk1 hk2
    have heq : β (k + 1) / (α (k + 1)) ^ p = w k * (α k / α (k + 1)) ^ p := by
      simp only [w]
      rw [Real.div_rpow (le_of_lt (hα.pos k)) (le_of_lt (hα.pos (k + 1))) p]
      have hne1 : (α k) ^ p ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (hα.pos k) p)
      have hne2 : (α (k + 1)) ^ p ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (hα.pos (k + 1)) p)
      field_simp
    rw [heq]
    have hmul : w k * (α k / α (k + 1)) ^ p ≤ (l + ε / 4) * (1 + ε / (4 * (l + ε / 4))) :=
      mul_le_mul hk1 hk2 (Real.rpow_nonneg (div_nonneg (le_of_lt (hα.pos k)) (le_of_lt (hα.pos (k + 1)))) p)
        (by linarith)
    have hcalc : (l + ε / 4) * (1 + ε / (4 * (l + ε / 4))) = l + ε / 2 := by
      have hne : l + ε / 4 ≠ 0 := by linarith
      field_simp
      ring
    linarith
  rw [Filter.eventually_atTop] at hshift_bound ⊢
  obtain ⟨N, hN⟩ := hshift_bound
  refine ⟨N + 1, fun k hk => ?_⟩
  have hkeq : k = (k - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
  rw [hkeq]
  exact hN (k - 1) (by omega)

/-- **Lemma 2.13** (`lem:orderrec`, `limsup` form):
`limsup_k (β_k / α_k^(1/(1+λ))) ≤ (M / τ)^(1/(1+λ))`. -/
theorem order_recursion {α β : ℕ → ℝ} {M τ lam : ℝ}
    (hβ : ∀ k, 0 ≤ β k) (hα : StepsizeSeq α)
    (hM : 0 < M) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hlam : 0 ≤ lam)
    (hrec : ∀ k, β (k + 1) ≤ α k * M + β k * (1 - τ * (β k) ^ lam)) :
    limsup (fun k => β k / (α k) ^ (1 / (1 + lam))) atTop ≤
      (M / τ) ^ (1 / (1 + lam)) := by
  have hev := order_recursion_eventually_le hβ hα hM hτ0 hτ1 hlam hrec
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop (fun k => β k / (α k) ^ (1 / (1 + lam))) := by
    refine ⟨0, fun a ha => ?_⟩
    rw [Filter.eventually_map] at ha
    obtain ⟨k, hk⟩ := ha.exists
    exact le_trans (div_nonneg (hβ k) (le_of_lt (Real.rpow_pos_of_pos (hα.pos k) _))) hk
  apply le_of_forall_pos_le_add
  intro ε hε
  exact limsup_le_of_le hcobdd (hev ε hε)

/-- **Lemma 2.13** (`IsBigO` consequence): `β_k = O(α_k^(1/(1+λ)))`. -/
theorem order_recursion_isBigO {α β : ℕ → ℝ} {M τ lam : ℝ}
    (hβ : ∀ k, 0 ≤ β k) (hα : StepsizeSeq α)
    (hM : 0 < M) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hlam : 0 ≤ lam)
    (hrec : ∀ k, β (k + 1) ≤ α k * M + β k * (1 - τ * (β k) ^ lam)) :
    β =O[atTop] (fun k => (α k) ^ (1 / (1 + lam))) := by
  have hev := order_recursion_eventually_le hβ hα hM hτ0 hτ1 hlam hrec 1 zero_lt_one
  rw [Asymptotics.isBigO_iff]
  refine ⟨(M / τ) ^ (1 / (1 + lam)) + 1, ?_⟩
  filter_upwards [hev] with k hk
  have hpos : 0 < (α k) ^ (1 / (1 + lam)) := Real.rpow_pos_of_pos (hα.pos k) _
  rw [Real.norm_of_nonneg (hβ k), Real.norm_of_nonneg (le_of_lt hpos)]
  exact (div_le_iff₀ hpos).mp hk

/-- **Remark 2.14** (Tightness of Lemma 2.13):
For any non-increasing positive sequence `(α_k)`, setting `β_k = (M/τ)^(1/(1+λ)) * α_k^(1/(1+λ))`
satisfies the recursion (2.8) and attains the upper bound with equality for every `k`. -/
theorem order_recursion_tight {α : ℕ → ℝ} {M τ lam : ℝ}
    (hα_pos : ∀ k, 0 < α k) (hα_anti : Antitone α)
    (hM : 0 < M) (hτ : 0 < τ) (hlam : 0 ≤ lam) :
    let p := 1 / (1 + lam)
    let β := fun k => (M / τ) ^ p * (α k) ^ p
    (∀ k, β (k + 1) ≤ α k * M + β k * (1 - τ * (β k) ^ lam)) ∧
    (∀ k, β k / (α k) ^ p = (M / τ) ^ p) := by
  intro p β
  have h1lam : 0 < 1 + lam := by linarith
  have hp0 : 0 < p := div_pos zero_lt_one h1lam
  have hpmul : p * (1 + lam) = 1 := one_div_mul_cancel (ne_of_gt h1lam)
  constructor
  · intro k
    have hβ_nonneg : 0 ≤ β k :=
      mul_nonneg (le_of_lt (Real.rpow_pos_of_pos (div_pos hM hτ) p))
        (le_of_lt (Real.rpow_pos_of_pos (hα_pos k) p))
    have hpow : β k * (β k) ^ lam = (β k) ^ (1 + lam) := by
      rw [Real.rpow_add' hβ_nonneg (ne_of_gt h1lam), Real.rpow_one]
    have hβpow : (β k) ^ (1 + lam) = (M / τ) * α k := by
      simp only [β]
      rw [Real.mul_rpow (le_of_lt (Real.rpow_pos_of_pos (div_pos hM hτ) p))
            (le_of_lt (Real.rpow_pos_of_pos (hα_pos k) p)),
          ← Real.rpow_mul (le_of_lt (div_pos hM hτ)), ← Real.rpow_mul (le_of_lt (hα_pos k)),
          hpmul, Real.rpow_one, Real.rpow_one]
    have hcancel : α k * M - τ * (β k * (β k) ^ lam) = 0 := by
      rw [hpow, hβpow]
      have hτne : τ ≠ 0 := ne_of_gt hτ
      field_simp; ring
    have hmono : β (k + 1) ≤ β k := by
      simp only [β]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (le_of_lt (hα_pos (k + 1))) (hα_anti (Nat.le_succ k)) (le_of_lt hp0))
        (le_of_lt (Real.rpow_pos_of_pos (div_pos hM hτ) p))
    linarith
  · intro k
    simp only [β]
    rw [mul_div_cancel_right₀ _ (ne_of_gt (Real.rpow_pos_of_pos (hα_pos k) p))]

/-! ### Lemma 3.1 (Averaged decrease with subsequence implication) -/

/-- **Lemma 3.1** (`lem:gamma-an-zero`):
Let `(d_k), (ν_k), (σ_k) ⊂ [0, ∞)` with `σ_k → 0` and `d_{k+1} ≤ d_k + σ_k - ν_k` for all `k`.
If for every strictly increasing subsequence `(n_k)`, `ν_{n_k} → 0` implies `d_{n_k} → 0`,
then `d_k → 0`. -/
theorem tendsto_zero_of_subseq_implication {d ν σ : ℕ → ℝ}
    (hd : ∀ k, 0 ≤ d k) (hν : ∀ k, 0 ≤ ν k) (_hσ_nn : ∀ k, 0 ≤ σ k)
    (hσ : Tendsto σ atTop (𝓝 0))
    (hrec : ∀ k, d (k + 1) ≤ d k + σ k - ν k)
    (himp : ∀ φ : ℕ → ℕ, StrictMono φ →
      Tendsto (ν ∘ φ) atTop (𝓝 0) → Tendsto (d ∘ φ) atTop (𝓝 0)) :
    Tendsto d atTop (𝓝 0) := by
  -- Step 1: Show that for every δ > 0, infinitely often ν k < δ.
  have hν_freq : ∀ δ > 0, ∃ᶠ k in atTop, ν k < δ := by
    intro δ hδ
    by_contra hnot
    rw [Filter.not_frequently] at hnot
    have hev_ν : ∀ᶠ k in atTop, δ ≤ ν k := by
      filter_upwards [hnot] with k hk using not_lt.mp hk
    have hev_σ : ∀ᶠ k in atTop, σ k ≤ δ / 2 := hσ.eventually (Iic_mem_nhds (half_pos hδ))
    have hcomb := hev_ν.and hev_σ
    rw [Filter.eventually_atTop] at hcomb
    obtain ⟨K, hK⟩ := hcomb
    have hind : ∀ n : ℕ, d (K + n) ≤ d K - (n : ℝ) * (δ / 2) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        obtain ⟨h1, h2⟩ := hK (K + n) (Nat.le_add_right K n)
        have hstep := hrec (K + n)
        rw [← Nat.add_assoc]
        push_cast
        linarith
    obtain ⟨N, hN⟩ := exists_nat_gt (d K / (δ / 2))
    have h1 : d K < (N : ℝ) * (δ / 2) := (div_lt_iff₀ (half_pos hδ)).mp hN
    linarith [hind N, hd (K + N)]
  -- Extract a strictly increasing subsequence along which ν → 0, hence d → 0.
  have hex_ν : ∀ m N : ℕ, ∃ k ≥ N, ν k < 1 / ((m : ℝ) + 1) := by
    intro m N
    have h1 := (Filter.frequently_atTop.mp (hν_freq (1 / ((m : ℝ) + 1)) (by positivity))) N
    exact h1
  let φ : ℕ → ℕ := Nat.rec
    (Classical.choose (hex_ν 0 0))
    (fun m prev => Classical.choose (hex_ν (m + 1) (prev + 1)))
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ (fun m => ?_)
    have hspec := (Classical.choose_spec (hex_ν (m + 1) (φ m + 1))).1
    exact Nat.lt_of_succ_le hspec
  have hφ_bound : ∀ m, ν (φ m) < 1 / ((m : ℝ) + 1) := by
    intro m
    cases m with
    | zero => exact (Classical.choose_spec (hex_ν 0 0)).2
    | succ m => exact (Classical.choose_spec (hex_ν (m + 1) (φ m + 1))).2
  have hν_sub : Tendsto (ν ∘ φ) atTop (𝓝 0) := by
    refine squeeze_zero (fun m => hν (φ m)) (fun m => le_of_lt (hφ_bound m)) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hd_sub : Tendsto (d ∘ φ) atTop (𝓝 0) := himp φ hφ_mono hν_sub
  -- Step 2: Prove d k → 0 by contradiction.
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra hnot
  push Not at hnot
  have hfreq_hi : ∃ᶠ k in atTop, ε ≤ d k := by
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨k, hkN, hkε⟩ := hnot N
    exact ⟨k, hkN, by rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hd k)] at hkε⟩
  have hfreq_lo : ∃ᶠ k in atTop, d k ≤ ε / 2 := by
    have hev_m : ∀ᶠ m in atTop, d (φ m) ≤ ε / 2 :=
      hd_sub.eventually (Iic_mem_nhds (half_pos hε))
    rw [Filter.frequently_atTop]
    intro N
    rw [Filter.eventually_atTop] at hev_m
    obtain ⟨M, hM⟩ := hev_m
    refine ⟨φ (max M N), le_trans (le_max_right M N) (hφ_mono.id_le _), hM _ (le_max_left M N)⟩
  -- Infinitely many crossings j with d j ≤ ε / 2 and d (j + 1) > ε / 2
  have hcross : ∃ᶠ j in atTop, d j ≤ ε / 2 ∧ ε / 2 < d (j + 1) := by
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨m, hmN, hdm⟩ := Filter.frequently_atTop.mp hfreq_lo N
    obtain ⟨r, hrm, hdr⟩ := Filter.frequently_atTop.mp hfreq_hi (m + 1)
    -- Let j_first be the first index ≥ m with d > ε / 2; then j = j_first - 1 works.
    classical
    have hex : ∃ t : ℕ, m ≤ t ∧ ε / 2 < d t := ⟨r, by omega, by linarith⟩
    set t := Nat.find hex
    have ht : m ≤ t ∧ ε / 2 < d t := Nat.find_spec hex
    have ht_gt : m < t := by
      rcases eq_or_lt_of_le ht.1 with heq | hlt
      · rw [← heq] at ht; linarith
      · exact hlt
    set j := t - 1
    have hj_eq : j + 1 = t := Nat.sub_add_cancel (by omega)
    have hjm : m ≤ j := by omega
    have hdj : d j ≤ ε / 2 := by
      have hnot_j := Nat.find_min hex (show j < t by omega)
      push Not at hnot_j
      exact hnot_j hjm
    refine ⟨j, le_trans hmN hjm, hdj, ?_⟩
    rw [hj_eq]; exact ht.2
  obtain ⟨ψ, hψ_mono, hψ_cross⟩ := Filter.extraction_of_frequently_atTop hcross
  have hν_le_σ : ∀ k, ν (ψ k) < σ (ψ k) := by
    intro k
    obtain ⟨hlo, hhi⟩ := hψ_cross k
    have hstep := hrec (ψ k)
    linarith
  have hν_ψ : Tendsto (ν ∘ ψ) atTop (𝓝 0) :=
    squeeze_zero (fun k => hν (ψ k)) (fun k => le_of_lt (hν_le_σ k))
      (hσ.comp hψ_mono.tendsto_atTop)
  have hd_ψ : Tendsto (d ∘ ψ) atTop (𝓝 0) := himp ψ hψ_mono hν_ψ
  have hd_succ_lim : Tendsto (fun k => d (ψ k) + σ (ψ k)) atTop (𝓝 0) := by
    simpa using hd_ψ.add (hσ.comp hψ_mono.tendsto_atTop)
  have hsmall : ∀ᶠ k in atTop, d (ψ k) + σ (ψ k) < ε / 2 :=
    hd_succ_lim.eventually (Iio_mem_nhds (half_pos hε))
  obtain ⟨k, hk⟩ := hsmall.exists
  have hstep := hrec (ψ k)
  have hhi := (hψ_cross k).2
  linarith [hν (ψ k)]

end Halpern
