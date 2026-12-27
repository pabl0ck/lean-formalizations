import Halpern.Operators.SCCRM
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Section 4.6: Circumcentered Reflection Method in Product Space (CRM)

This module formalizes the product-space reformulation of the convex feasibility problem
and the CRM operator from Section 4.6:

* Product space `ProdSpace E m := PiLp 2 (fun _ : Fin m => E)`, product constraint set
  `W = prodSet U`, diagonal subspace `D = diagSet E m`, and the two-set family
  `crmSets U = ![W, D]`.
* Explicit projection formulas `metricProj_prodSet` and `metricProj_diagSet`.
* The CRM operator `crmOp U z = circ(z, R_W z, R_D (R_W z))`.
* Self-contained proofs from first principles of **Lemma 3** and **Lemma 5** of
  Behling–Bello-Cruz–Santos (2021) (`crmOp_mem_diag`, `crmOp_eq_proj_hyperplane_inter_diag`,
  `crmOp_fqne`).
* Verification of **Assumption 2.3** on the diagonal `D` (`crmOp_localDecreaseOn`) with
  constant `c₀ = 1`, invariance `z_k ∈ D`, and the resulting Halpern-CRM strong convergence
  and explicit Hölder rate theorems (both in product space and for the recovered iterates
  in `E`).
-/

open Set Filter Metric Topology BigOperators Finset WithLp
open scoped RealInnerProductSpace Classical

namespace Halpern

section ProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : ℕ}

/-- Product Hilbert space `E^m` equipped with the `L^2` inner product
`⟪z, w⟫ = ∑ i, ⟪z i, w i⟫`. -/
abbrev ProdSpace (E : Type*) (m : ℕ) := PiLp 2 (fun _ : Fin m => E)

/-- Diagonal embedding `u ↦ (u, …, u) ∈ E^m`. -/
def diagVec (m : ℕ) (u : E) : ProdSpace E m :=
  WithLp.toLp 2 (fun _ : Fin m => u)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
@[simp]
lemma diagVec_apply (m : ℕ) (u : E) (i : Fin m) : diagVec m u i = u := rfl

/-- Product constraint set `W = U_1 × ⋯ × U_m ⊆ E^m`. -/
def prodSet (U : Fin m → Set E) : Set (ProdSpace E m) :=
  {z | ∀ i : Fin m, z i ∈ U i}

/-- Diagonal subspace `D = {(u, …, u) : u ∈ E} ⊆ E^m`. -/
def diagSet (E : Type*) (m : ℕ) : Set (ProdSpace E m) :=
  {z | ∃ u : E, z = diagVec m u}

/-- Two-set product-space feasibility family `![W, D]`. -/
def crmSets (U : Fin m → Set E) : Fin 2 → Set (ProdSpace E m) :=
  ![prodSet U, diagSet E m]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
lemma mem_interSet_crmSets_iff {U : Fin m → Set E} {z : ProdSpace E m} :
    z ∈ interSet (crmSets U) ↔ z ∈ prodSet U ∧ z ∈ diagSet E m := by
  simp only [interSet, Set.mem_iInter, Fin.forall_fin_two, crmSets, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
lemma diagVec_mem_interSet_crmSets {U : Fin m → Set E} {s : E} (hs : s ∈ interSet U) :
    diagVec m s ∈ interSet (crmSets U) := by
  rw [mem_interSet_crmSets_iff]
  exact ⟨fun i => Set.mem_iInter.mp hs i, ⟨s, rfl⟩⟩

omit [InnerProductSpace ℝ E] in
lemma prodSet_isClosed {U : Fin m → Set E} (hU_cl : ∀ i, IsClosed (U i)) :
    IsClosed (prodSet U) := by
  have heq : prodSet U = ⋂ i : Fin m, (fun z : ProdSpace E m => z i) ⁻¹' U i := by
    ext z; simp [prodSet]
  rw [heq]
  exact isClosed_iInter (fun i => (hU_cl i).preimage (PiLp.continuous_apply 2 _ i))

lemma prodSet_convex {U : Fin m → Set E} (hU_cvx : ∀ i, Convex ℝ (U i)) :
    Convex ℝ (prodSet U) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab i
  exact hU_cvx i (hz₁ i) (hz₂ i) ha hb hab

omit [InnerProductSpace ℝ E] in
lemma diagSet_isClosed [NeZero m] : IsClosed (diagSet E m) := by
  let i0 : Fin m := ⟨0, NeZero.pos m⟩
  have heq : diagSet E m = ⋂ i : Fin m, {z : ProdSpace E m | z i = z i0} := by
    ext z
    simp only [diagSet, Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · rintro ⟨u, rfl⟩ i; rfl
    · intro h
      refine ⟨z i0, ?_⟩
      ext i
      exact h i
  rw [heq]
  exact isClosed_iInter (fun i =>
    isClosed_eq (PiLp.continuous_apply 2 _ i) (PiLp.continuous_apply 2 _ i0))

lemma diagSet_convex : Convex ℝ (diagSet E m) := by
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ a b _ _ _
  refine ⟨a • u + b • v, ?_⟩
  ext i; rfl

omit [InnerProductSpace ℝ E] in
lemma diagSet_add_mem {z₁ z₂ : ProdSpace E m} (h₁ : z₁ ∈ diagSet E m) (h₂ : z₂ ∈ diagSet E m) :
    z₁ + z₂ ∈ diagSet E m := by
  rcases h₁ with ⟨u₁, rfl⟩
  rcases h₂ with ⟨u₂, rfl⟩
  exact ⟨u₁ + u₂, by ext i; rfl⟩

omit [InnerProductSpace ℝ E] in
lemma diagSet_sub_mem {z₁ z₂ : ProdSpace E m} (h₁ : z₁ ∈ diagSet E m) (h₂ : z₂ ∈ diagSet E m) :
    z₁ - z₂ ∈ diagSet E m := by
  rcases h₁ with ⟨u₁, rfl⟩
  rcases h₂ with ⟨u₂, rfl⟩
  exact ⟨u₁ - u₂, by ext i; rfl⟩

lemma diagSet_smul_mem (t : ℝ) {z : ProdSpace E m} (hz : z ∈ diagSet E m) :
    t • z ∈ diagSet E m := by
  rcases hz with ⟨u, rfl⟩
  exact ⟨t • u, by ext i; rfl⟩

/-- Explicit componentwise formula for `P_W(z)`: `(P_W z)_i = P_{U_i}(z_i)`. -/
lemma metricProj_prodSet [CompleteSpace E] {U : Fin m → Set E}
    (hU_ne : ∀ i, (U i).Nonempty) (hU_cl : ∀ i, IsClosed (U i)) (hU_cvx : ∀ i, Convex ℝ (U i))
    (z : ProdSpace E m) :
    metricProj (prodSet U) z = WithLp.toLp 2 (fun i : Fin m => metricProj (U i) (z i)) := by
  have hW_ne : (prodSet U).Nonempty :=
    ⟨WithLp.toLp 2 (fun i => Classical.choose (hU_ne i)), fun i => Classical.choose_spec (hU_ne i)⟩
  apply eq_metricProj_of_inner_le_zero hW_ne (prodSet_isClosed hU_cl) (prodSet_convex hU_cvx)
  · intro i
    exact metricProj_mem (hU_ne i) (hU_cl i) (hU_cvx i) (z i)
  · intro w hw
    rw [PiLp.inner_apply]
    exact Finset.sum_nonpos (fun i _ =>
      metricProj_inner_le_zero (hU_ne i) (hU_cl i) (hU_cvx i) (z i) (w i) (hw i))

/-- Explicit average formula for `P_D(z)`: `(P_D z)_i = (1/m) ∑_j z_j`. -/
lemma metricProj_diagSet [CompleteSpace E] [NeZero m] (z : ProdSpace E m) :
    metricProj (diagSet E m) z = diagVec m (((1 : ℝ) / (m : ℝ)) • ∑ j : Fin m, z j) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  have hD_ne : (diagSet E m).Nonempty := ⟨diagVec m 0, ⟨0, rfl⟩⟩
  set avg : E := ((1 : ℝ) / (m : ℝ)) • ∑ j : Fin m, z j
  apply eq_metricProj_of_inner_le_zero hD_ne diagSet_isClosed diagSet_convex ⟨avg, rfl⟩
  rintro _ ⟨w, rfl⟩
  rw [PiLp.inner_apply]
  have hsum : ∑ i : Fin m, ⟪z i - avg, w - avg⟫ = 0 := by
    rw [← sum_inner]
    have hzero : ∑ i : Fin m, (z i - avg) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ]
      simp only [avg, smul_smul, mul_one_div_cancel hm_ne, one_smul, sub_self]
    rw [hzero, inner_zero_left]
  exact le_of_eq hsum

/-- Orthogonality of `z - P_D(z)` to every element of the diagonal subspace `D`. -/
lemma inner_sub_metricProj_diagSet_eq_zero [CompleteSpace E] [NeZero m]
    (z : ProdSpace E m) {w : ProdSpace E m} (hw : w ∈ diagSet E m) :
    ⟪z - metricProj (diagSet E m) z, w⟫ = 0 := by
  rcases hw with ⟨u, rfl⟩
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (NeZero.pos m))
  rw [metricProj_diagSet, PiLp.inner_apply]
  set avg : E := ((1 : ℝ) / (m : ℝ)) • ∑ j : Fin m, z j
  have hzero : ∑ i : Fin m, (z i - avg) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ]
    simp only [avg, smul_smul, mul_one_div_cancel hm_ne, one_smul, sub_self]
  change ∑ i : Fin m, ⟪z i - avg, u⟫ = 0
  rw [← sum_inner, hzero, inner_zero_left]

/-- Linearity of `P_D` on linear combinations of vectors. -/
lemma metricProj_diagSet_sub [CompleteSpace E] [NeZero m] (z₁ z₂ : ProdSpace E m) :
    metricProj (diagSet E m) (z₁ - z₂) =
      metricProj (diagSet E m) z₁ - metricProj (diagSet E m) z₂ := by
  rw [metricProj_diagSet, metricProj_diagSet, metricProj_diagSet]
  ext i
  simp only [diagVec_apply, PiLp.sub_apply, Finset.sum_sub_distrib, smul_sub]

lemma metricProj_diagSet_smul [CompleteSpace E] [NeZero m] (a : ℝ) (z : ProdSpace E m) :
    metricProj (diagSet E m) (a • z) = a • metricProj (diagSet E m) z := by
  rw [metricProj_diagSet, metricProj_diagSet]
  ext i
  simp only [diagVec_apply, PiLp.smul_apply]
  rw [← Finset.smul_sum, smul_comm]

lemma metricProj_diagSet_self [CompleteSpace E] [NeZero m] {z : ProdSpace E m}
    (hz : z ∈ diagSet E m) : metricProj (diagSet E m) z = z :=
  metricProj_eq_self diagSet_isClosed diagSet_convex hz

/-- Projection onto `W ∩ D` of a diagonal vector `(x₀, …, x₀)` is `(P_S(x₀), …, P_S(x₀))`. -/
lemma metricProj_interSet_crmSets_diagVec [CompleteSpace E] [NeZero m] {U : Fin m → Set E}
    (hU_cl : ∀ i, IsClosed (U i)) (hU_cvx : ∀ i, Convex ℝ (U i))
    (hS_ne : (interSet U).Nonempty) (x₀ : E) :
    metricProj (interSet (crmSets U)) (diagVec m x₀) =
      diagVec m (metricProj (interSet U) x₀) := by
  have hS_cl : IsClosed (interSet U) := interSet_isClosed hU_cl
  have hS_cvx : Convex ℝ (interSet U) := interSet_convex hU_cvx
  have hC_ne : (interSet (crmSets U)).Nonempty :=
    let ⟨s, hs⟩ := hS_ne; ⟨diagVec m s, diagVec_mem_interSet_crmSets hs⟩
  have hC_cl : IsClosed (interSet (crmSets U)) := by
    apply interSet_isClosed
    intro i; fin_cases i
    · exact prodSet_isClosed hU_cl
    · exact diagSet_isClosed
  have hC_cvx : Convex ℝ (interSet (crmSets U)) := by
    apply interSet_convex
    intro i; fin_cases i
    · exact prodSet_convex hU_cvx
    · exact diagSet_convex
  apply eq_metricProj_of_inner_le_zero hC_ne hC_cl hC_cvx
    (diagVec_mem_interSet_crmSets (metricProj_mem hS_ne hS_cl hS_cvx x₀))
  intro w hw
  rw [mem_interSet_crmSets_iff] at hw
  rcases hw.2 with ⟨u, rfl⟩
  have hu : u ∈ interSet U := Set.mem_iInter.mpr hw.1
  rw [PiLp.inner_apply]
  exact Finset.sum_nonpos (fun _ _ =>
    metricProj_inner_le_zero hS_ne hS_cl hS_cvx x₀ u hu)

omit [InnerProductSpace ℝ E] in
/-- Norm scaling between `E` and the diagonal in `ProdSpace E m`:
`‖diagVec m u‖ = √m * ‖u‖`. -/
lemma norm_diagVec (u : E) : ‖diagVec m u‖ = Real.sqrt (m : ℝ) * ‖u‖ := by
  have hsq : ‖diagVec m u‖ ^ 2 = (m : ℝ) * ‖u‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hrhs_nn : 0 ≤ Real.sqrt (m : ℝ) * ‖u‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u)
  have hsq2 : (Real.sqrt (m : ℝ) * ‖u‖) ^ 2 = (m : ℝ) * ‖u‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
  nlinarith [norm_nonneg (diagVec m u)]

end ProductSpace

/-! ### CRM Operator in Product Space and Lemmas 3 & 5 of [crmprod] -/

section CRMOperator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {m : ℕ}

/-- The CRM operator in product space (Section 4.6):
`T_CRM(z) = circ(z, R_W(z), R_D(R_W(z)))`. -/
noncomputable def crmOp (U : Fin m → Set E) (z : ProdSpace E m) : ProdSpace E m :=
  circumcenter z (reflector (prodSet U) z) (reflector (diagSet E m) (reflector (prodSet U) z))

/-- Separating hyperplane `H_z` from `[crmprod, Lemma 3]`:
`H_z = {y | ⟪y - P_W(z), z - P_W(z)⟫ = 0}` for `z ∉ W`, and `H_z = W` for `z ∈ W`. -/
noncomputable def crmHyperplane (U : Fin m → Set E) (z : ProdSpace E m) : Set (ProdSpace E m) :=
  if z ∈ prodSet U then prodSet U
  else {y : ProdSpace E m | ⟪y - metricProj (prodSet U) z, z - metricProj (prodSet U) z⟫ = 0}

/-- Main geometric characterization of `crmOp` on the diagonal `D`, proving
**[crmprod, Lemma 3]** and **[crmprod, Lemma 5]** simultaneously from first principles:
for any `z ∈ D`,
1. `T_CRM(z) ∈ D`,
2. `T_CRM(z) = P_{H_z ∩ D}(z)`,
3. for every `s ∈ W ∩ D`, `‖T_CRM(z) - s‖^2 ≤ ‖z - s‖^2 - ‖z - T_CRM(z)‖^2`, and
4. `‖z - T_CRM(z)‖ ≥ dist(z, W)`. -/
theorem crmOp_geom_properties [NeZero m] {U : Fin m → Set E}
    (hU_cl : ∀ i, IsClosed (U i)) (hU_cvx : ∀ i, Convex ℝ (U i))
    (hS_ne : (interSet U).Nonempty)
    {z : ProdSpace E m} (hzD : z ∈ diagSet E m) :
    crmOp U z ∈ diagSet E m ∧
    crmOp U z = metricProj (crmHyperplane U z ∩ diagSet E m) z ∧
    (∀ s ∈ interSet (crmSets U), ‖crmOp U z - s‖ ^ 2 ≤ ‖z - s‖ ^ 2 - ‖z - crmOp U z‖ ^ 2) ∧
    Metric.infDist z (prodSet U) ≤ ‖z - crmOp U z‖ := by
  have hW_cl : IsClosed (prodSet U) := prodSet_isClosed hU_cl
  have hW_cvx : Convex ℝ (prodSet U) := prodSet_convex hU_cvx
  obtain ⟨s₀, hs₀⟩ := hS_ne
  have hs₀_mem : diagVec m s₀ ∈ interSet (crmSets U) := diagVec_mem_interSet_crmSets hs₀
  have hW_ne : (prodSet U).Nonempty := ⟨diagVec m s₀, (mem_interSet_crmSets_iff.mp hs₀_mem).1⟩
  have hD_cl : IsClosed (diagSet E m) := diagSet_isClosed
  have hD_cvx : Convex ℝ (diagSet E m) := diagSet_convex
  by_cases hzW : z ∈ prodSet U
  · -- Trivial case: z ∈ W ∩ D, so R_W z = z, R_D(R_W z) = z, C(z) = z.
    have hPW : metricProj (prodSet U) z = z := metricProj_eq_self hW_cl hW_cvx hzW
    have hPD : metricProj (diagSet E m) z = z := metricProj_diagSet_self hzD
    have hRW : reflector (prodSet U) z = z := by
      simp only [reflector, hPW, two_smul]; abel
    have hRDRW : reflector (diagSet E m) (reflector (prodSet U) z) = z := by
      rw [hRW]; simp only [reflector, hPD, two_smul]; abel
    have hisc : IsCircumcenter z (reflector (prodSet U) z)
        (reflector (diagSet E m) (reflector (prodSet U) z)) z := by
      refine ⟨⟨0, 0, by simp⟩, by rw [hRW], by rw [hRDRW]⟩
    have hC_eq : crmOp U z = z := circumcenter_eq_of_isCircumcenter hisc
    refine ⟨by rwa [hC_eq], ?_, ?_, ?_⟩
    · simp only [hC_eq, crmHyperplane, hzW, ↓reduceIte]
      exact (metricProj_eq_self (hW_cl.inter hD_cl) (hW_cvx.inter hD_cvx) ⟨hzW, hzD⟩).symm
    · intro s _; rw [hC_eq]; simp
    · rw [hC_eq, Metric.infDist_zero_of_mem hzW]; simp
  · -- Non-trivial case: z ∈ D \ W.
    set p := metricProj (prodSet U) z
    have hpW : p ∈ prodSet U := metricProj_mem hW_ne hW_cl hW_cvx z
    have hzp_ne : z - p ≠ 0 := by
      intro h0
      have : z = p := sub_eq_zero.mp h0
      exact hzW (this ▸ hpW)
    have hzp_pos : 0 < ‖z - p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hzp_ne)
    set q := metricProj (diagSet E m) p
    have hqD : q ∈ diagSet E m := by
      simp only [q, metricProj_diagSet]; exact ⟨_, rfl⟩
    -- Prove q ≠ z (since ⟪z - q, z - s₀_vec⟫ = ⟪z - p, z - s₀_vec⟫ ≥ ‖z - p‖^2 > 0)!
    have hqz_ne : q - z ≠ 0 := by
      intro h0
      have hqz : q = z := sub_eq_zero.mp h0
      set s_vec := diagVec m s₀
      have hsW : s_vec ∈ prodSet U := (mem_interSet_crmSets_iff.mp hs₀_mem).1
      have hsD : s_vec ∈ diagSet E m := (mem_interSet_crmSets_iff.mp hs₀_mem).2
      have hzsD : z - s_vec ∈ diagSet E m := diagSet_sub_mem hzD hsD
      have horth : ⟪p - q, z - s_vec⟫ = 0 := inner_sub_metricProj_diagSet_eq_zero p hzsD
      have hinner_p : ⟪z - p, s_vec - p⟫ ≤ 0 := metricProj_inner_le_zero hW_ne hW_cl hW_cvx z s_vec hsW
      have hsplit : z - s_vec = (z - p) - (s_vec - p) := by abel
      have hge : ‖z - p‖ ^ 2 ≤ ⟪z - p, z - s_vec⟫ := by
        rw [hsplit, inner_sub_right, real_inner_self_eq_norm_sq]
        linarith
      have heq0 : ⟪z - p, z - s_vec⟫ = 0 := by
        have : z - p = -(p - q) := by rw [hqz]; abel
        rw [this, inner_neg_left, horth, neg_zero]
      linarith
    have hqz_pos : 0 < ‖q - z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hqz_ne)
    -- Define explicit circumcenter y = z + t • (q - z) with t = ‖z - p‖^2 / ‖q - z‖^2 > 0!
    set t := ‖z - p‖ ^ 2 / ‖q - z‖ ^ 2
    have ht_pos : 0 < t := div_pos hzp_pos hqz_pos
    set y := z + t • (q - z)
    have hyD : y ∈ diagSet E m :=
      diagSet_add_mem hzD (diagSet_smul_mem t (diagSet_sub_mem hqD hzD))
    -- Compute r = R_W(z) and r' = R_D(R_W(z))
    set r := reflector (prodSet U) z
    set r' := reflector (diagSet E m) r
    have hPDr : metricProj (diagSet E m) r = (2 : ℝ) • q - z := by
      simp only [r, reflector]
      rw [metricProj_diagSet_sub, metricProj_diagSet_smul, metricProj_diagSet_self hzD]
    -- Show r - z + (r' - z) = 4 • (q - z)
    have hsum_rr' : (r - z) + (r' - z) = (4 : ℝ) • (q - z) := by
      simp only [r', reflector, hPDr]
      module
    -- Verify y is the circumcenter of (z, r, r')!
    have hinner_yp : ⟪y - p, z - p⟫ = 0 := by
      have hsplit : y - p = (z - p) + t • (q - z) := by simp only [y]; abel
      rw [hsplit, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq]
      simp only [conj_trivial]
      -- Compute ⟪q - z, z - p⟫ = -‖q - z‖^2 using p - q ⊥ D!
      have hqz_zp : ⟪q - z, z - p⟫ = -‖q - z‖ ^ 2 := by
        have hdecomp : z - p = -(q - z) - (p - q) := by abel
        have horth : ⟪p - q, q - z⟫ = 0 :=
          inner_sub_metricProj_diagSet_eq_zero p (diagSet_sub_mem hqD hzD)
        rw [hdecomp, inner_sub_right, inner_neg_right, real_inner_self_eq_norm_sq,
          real_inner_comm (p - q) (q - z), horth, sub_zero]
      rw [hqz_zp]
      simp only [t]
      field_simp [ne_of_gt hqz_pos]
      ring
    have hisc : IsCircumcenter z r r' y := by
      refine ⟨⟨t / 4, t / 4, ?_⟩, ?_, ?_⟩
      · calc y = z + t • (q - z) := rfl
          _ = z + (t / 4) • ((4 : ℝ) • (q - z)) := by
              rw [smul_smul]; congr 2; ring
          _ = z + (t / 4) • ((r - z) + (r' - z)) := by rw [hsum_rr']
          _ = z + (t / 4) • (r - z) + (t / 4) • (r' - z) := by rw [smul_add, add_assoc]
      · -- ‖y - z‖ = ‖y - r‖ from ⟪y - p, z - p⟫ = 0 (since r = 2p - z)
        have hsq : ‖y - r‖ ^ 2 = ‖y - z‖ ^ 2 := by
          have h1 : y - z = (y - p) - (z - p) := by abel
          have h2 : y - r = (y - p) + (z - p) := by simp only [r, reflector, two_smul]; abel
          rw [h1, h2, norm_sub_sq_real, norm_add_sq_real, hinner_yp]
          ring
        nlinarith [norm_nonneg (y - z), norm_nonneg (y - r)]
      · -- ‖y - r'‖ = ‖y - r‖ = ‖y - z‖ since y - P_D r ∈ D and r - P_D r ⊥ D
        have hsq_rr' : ‖y - r'‖ ^ 2 = ‖y - r‖ ^ 2 := by
          set pr := metricProj (diagSet E m) r
          have hprD : pr ∈ diagSet E m := by
            simp only [pr, hPDr]; exact diagSet_sub_mem (diagSet_smul_mem 2 hqD) hzD
          have horth : ⟪r - pr, y - pr⟫ = 0 :=
            inner_sub_metricProj_diagSet_eq_zero r (diagSet_sub_mem hyD hprD)
          have h1 : y - r = (y - pr) - (r - pr) := by abel
          have h2 : y - r' = (y - pr) + (r - pr) := by simp only [r', reflector, pr, two_smul]; abel
          rw [h1, h2, norm_sub_sq_real, norm_add_sq_real, real_inner_comm (r - pr) (y - pr), horth]
          ring
        have hsq_zr : ‖y - r‖ ^ 2 = ‖y - z‖ ^ 2 := by
          have h1 : y - z = (y - p) - (z - p) := by abel
          have h2 : y - r = (y - p) + (z - p) := by simp only [r, reflector, two_smul]; abel
          rw [h1, h2, norm_sub_sq_real, norm_add_sq_real, hinner_yp]
          ring
        nlinarith [norm_nonneg (y - z), norm_nonneg (y - r')]
    have hC_eq : crmOp U z = y := circumcenter_eq_of_isCircumcenter hisc
    -- Key variational inequality for ANY w ∈ D: ⟪z - y, w - y⟫ = t * ⟪z - p, w - p⟫!
    have hvar : ∀ w ∈ diagSet E m, ⟪z - y, w - y⟫ = t * ⟪z - p, w - p⟫ := by
      intro w hwD
      have hwyD : w - y ∈ diagSet E m := diagSet_sub_mem hwD hyD
      have hzy : z - y = t • (z - q) := by simp only [y, smul_sub]; abel
      have horth : ⟪p - q, w - y⟫ = 0 := inner_sub_metricProj_diagSet_eq_zero p hwyD
      have h1 : ⟪z - q, w - y⟫ = ⟪z - p, w - y⟫ := by
        have hdecomp : z - q = (z - p) + (p - q) := by abel
        rw [hdecomp, inner_add_left, horth, add_zero]
      have h2 : ⟪z - p, w - y⟫ = ⟪z - p, w - p⟫ := by
        have hdecomp : w - y = (w - p) - (y - p) := by abel
        rw [hdecomp, inner_sub_right, real_inner_comm (y - p) (z - p), hinner_yp, sub_zero]
      rw [hzy, inner_smul_left]
      simp only [conj_trivial]
      rw [h1, h2]
    -- Now conclude all four claims!
    refine ⟨by rwa [hC_eq], ?_, ?_, ?_⟩
    · -- Claim 2 ([crmprod, Lemma 3]): C(z) = P_{H_z ∩ D}(z)
      simp only [hC_eq, crmHyperplane, hzW, ↓reduceIte]
      set Hz : Set (ProdSpace E m) := {w | ⟪w - p, z - p⟫ = 0}
      have hyHz : y ∈ Hz := hinner_yp
      have hHz_cl : IsClosed Hz :=
        isClosed_eq ((continuous_id.sub continuous_const).inner continuous_const) continuous_const
      have hHz_cvx : Convex ℝ Hz := by
        intro w₁ hw₁ w₂ hw₂ a b _ _ hab
        show ⟪a • w₁ + b • w₂ - p, z - p⟫ = 0
        have heq : a • w₁ + b • w₂ - p = a • (w₁ - p) + b • (w₂ - p) := by
          calc a • w₁ + b • w₂ - p
              = a • w₁ + b • w₂ - (a + b) • p := by rw [hab, one_smul]
            _ = a • (w₁ - p) + b • (w₂ - p) := by rw [add_smul, smul_sub, smul_sub]; abel
        rw [heq, inner_add_left, inner_smul_left, inner_smul_left]
        simp only [conj_trivial]
        rw [hw₁, hw₂]; ring
      symm
      apply eq_metricProj_of_inner_le_zero (X := Hz ∩ diagSet E m)
        ⟨y, ⟨hyHz, hyD⟩⟩ (hHz_cl.inter hD_cl) (hHz_cvx.inter hD_cvx) ⟨hyHz, hyD⟩
      intro w ⟨hwHz, hwD⟩
      rw [hvar w hwD, real_inner_comm (w - p) (z - p), hwHz, mul_zero]
    · -- Claim 3 ([crmprod, Lemma 5]): ‖C(z) - s‖^2 ≤ ‖z - s‖^2 - ‖z - C(z)‖^2 for s ∈ W ∩ D
      intro s hs
      rw [hC_eq]
      rw [mem_interSet_crmSets_iff] at hs
      have hinner_le : ⟪z - y, s - y⟫ ≤ 0 := by
        rw [hvar s hs.2]
        exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht_pos)
          (metricProj_inner_le_zero hW_ne hW_cl hW_cvx z s hs.1)
      have hpy := norm_sub_sq_ge_of_inner_le_zero hinner_le
      linarith
    · -- Claim 4: dist(z, W) ≤ ‖z - C(z)‖ (via ‖z - y‖ ≥ dist(z, H_z) = ‖z - p‖ = dist(z, W))
      rw [hC_eq, ← metricProj_norm_eq_infDist hW_ne hW_cl hW_cvx z]
      have hdist_Hz : Metric.infDist z {w : ProdSpace E m | ⟪z - p, w - p⟫ = 0} = ‖z - p‖ :=
        infDist_supportingHyperplane z p
      rw [← hdist_Hz, ← dist_eq_norm]
      apply Metric.infDist_le_dist_of_mem
      show ⟪z - p, y - p⟫ = 0
      rw [real_inner_comm]; exact hinner_yp

/-- **Section 4.6 (Verification of Assumption 2.3 for CRM in product space)**:
`T_CRM` satisfies `LocalDecreaseOn (crmSets U) (diagSet E m) (crmOp U) 1`. -/
theorem crmOp_localDecreaseOn [NeZero m] {U : Fin m → Set E}
    (hU_cl : ∀ i, IsClosed (U i)) (hU_cvx : ∀ i, Convex ℝ (U i))
    (hS_ne : (interSet U).Nonempty) :
    LocalDecreaseOn (crmSets U) (diagSet E m) (crmOp U) 1 := by
  refine ⟨zero_lt_one, fun s hs z hzD => ?_⟩
  obtain ⟨_, _, hfqne, hdist_ge⟩ := crmOp_geom_properties hU_cl hU_cvx hS_ne hzD
  -- Since z ∈ D, δ(z) = max{dist(z, W), dist(z, D)} = dist(z, W)!
  have hδ_eq : maxViolation (crmSets U) z = Metric.infDist z (prodSet U) := by
    apply le_antisymm
    · rw [maxViolation_le_iff]
      intro i; fin_cases i
      · exact le_rfl
      · change Metric.infDist z (diagSet E m) ≤ Metric.infDist z (prodSet U)
        rw [Metric.infDist_zero_of_mem hzD]
        exact Metric.infDist_nonneg
    · exact infDist_le_maxViolation (crmSets U) z 0
  have h1 := hfqne s hs
  have hnn_dist : 0 ≤ Metric.infDist z (prodSet U) := Metric.infDist_nonneg
  have hsq : (maxViolation (crmSets U) z) ^ 2 ≤ ‖z - crmOp U z‖ ^ 2 := by
    rw [hδ_eq]
    exact sq_le_sq' (by linarith [norm_nonneg (z - crmOp U z)]) hdist_ge
  linarith

/-- All Halpern-CRM iterates starting from `z_0 = (x₀, …, x₀) ∈ D` stay in the diagonal `D`. -/
lemma halpernCRM_mem_diag [NeZero m] {U : Fin m → Set E}
    (hU_cl : ∀ i, IsClosed (U i)) (hU_cvx : ∀ i, Convex ℝ (U i))
    (hS_ne : (interSet U).Nonempty)
    {α : ℕ → ℝ} (hα : ∀ k, 0 ≤ α k ∧ α k ≤ 1) (x₀ : E) (k : ℕ) :
    halpernIter (crmOp U) α (diagVec m x₀) k ∈ diagSet E m := by
  induction k with
  | zero => exact ⟨x₀, rfl⟩
  | succ k ih =>
    rw [halpernIter_succ]
    have hT_mem : crmOp U (halpernIter (crmOp U) α (diagVec m x₀) k) ∈ diagSet E m :=
      (crmOp_geom_properties hU_cl hU_cvx hS_ne ih).1
    exact diagSet_convex ⟨x₀, rfl⟩ hT_mem (hα k).1 (sub_nonneg.mpr (hα k).2)
      (add_sub_cancel (α k) 1)

/-- Recovered `E`-iterate `x_k = (z_k)_0` of the Halpern-CRM iteration in product space. -/
noncomputable def halpernCRMRecovered [NeZero m] (U : Fin m → Set E) (α : ℕ → ℝ) (x₀ : E)
    (k : ℕ) : E :=
  halpernIter (crmOp U) α (diagVec m x₀) k ⟨0, NeZero.pos m⟩

/-- Global convergence of Halpern-CRM (Theorem 3.2 applied to Section 4.6),
both in product space (`z_k → (P_S x₀, …, P_S x₀)`) and for the recovered iterate
(`x_k → P_S x₀`). -/
theorem halpernCRM_tendsto_metricProj [FiniteDimensional ℝ E] [NeZero m] {U : Fin m → Set E}
    (hU_cl : ∀ i, IsClosed (U i)) (hU_cvx : ∀ i, Convex ℝ (U i))
    (hS_ne : (interSet U).Nonempty)
    {α : ℕ → ℝ} {x₀ : E}
    (hα_mem : ∀ k, 0 ≤ α k ∧ α k ≤ 1)
    (hα_zero : Tendsto α atTop (𝓝 0))
    (hα_sum : Tendsto (fun N => ∑ k ∈ Finset.range N, α k) atTop atTop) :
    Tendsto (halpernIter (crmOp U) α (diagVec m x₀)) atTop
      (𝓝 (diagVec m (metricProj (interSet U) x₀))) ∧
    Tendsto (halpernCRMRecovered U α x₀) atTop (𝓝 (metricProj (interSet U) x₀)) := by
  have hC_cl : ∀ i : Fin 2, IsClosed (crmSets U i) := by
    intro i; fin_cases i
    · exact prodSet_isClosed hU_cl
    · exact diagSet_isClosed
  have hC_cvx : ∀ i : Fin 2, Convex ℝ (crmSets U i) := by
    intro i; fin_cases i
    · exact prodSet_convex hU_cvx
    · exact diagSet_convex
  have hC_ne : (interSet (crmSets U)).Nonempty :=
    let ⟨s, hs⟩ := hS_ne; ⟨diagVec m s, diagVec_mem_interSet_crmSets hs⟩
  have hdec_on := crmOp_localDecreaseOn hU_cl hU_cvx hS_ne
  have hdec : ∀ k, ∀ s ∈ interSet (crmSets U),
      ‖crmOp U (halpernIter (crmOp U) α (diagVec m x₀) k) - s‖ ^ 2 ≤
        ‖halpernIter (crmOp U) α (diagVec m x₀) k - s‖ ^ 2 -
          1 * (maxViolation (crmSets U) (halpernIter (crmOp U) α (diagVec m x₀) k)) ^ 2 :=
    fun k s hs => hdec_on.2 s hs _ (halpernCRM_mem_diag hU_cl hU_cvx hS_ne hα_mem x₀ k)
  have htend_prod : Tendsto (halpernIter (crmOp U) α (diagVec m x₀)) atTop
      (𝓝 (metricProj (interSet (crmSets U)) (diagVec m x₀))) :=
    halpernSeq_tendsto_metricProj hC_cl hC_cvx hC_ne zero_lt_one hdec hα_mem hα_zero hα_sum
  rw [metricProj_interSet_crmSets_diagVec hU_cl hU_cvx hS_ne x₀] at htend_prod
  refine ⟨htend_prod, ?_⟩
  exact ((PiLp.continuous_apply 2 (fun _ : Fin m => E) ⟨0, NeZero.pos m⟩).continuousAt.tendsto).comp
    htend_prod

/-- Explicit norm-error rate of Halpern-CRM under `γ`-Hölder regularity of `(W, D)`
(Theorem 3.4 applied to Section 4.6). -/
theorem halpernCRM_norm_isBigO [FiniteDimensional ℝ E] [NeZero m] {U : Fin m → Set E}
    (hU_cl : ∀ i, IsClosed (U i)) (hU_cvx : ∀ i, Convex ℝ (U i))
    (hS_ne : (interSet U).Nonempty)
    {α : ℕ → ℝ} {x₀ : E} {γ : ℝ}
    (hα : StepsizeSeq α) (hreg : HolderRegular (crmSets U) γ) :
    (fun k => ‖halpernCRMRecovered U α x₀ k - metricProj (interSet U) x₀‖) =O[atTop]
      (fun k => (α k) ^ (γ / (4 - 2 * γ))) := by
  have hC_cl : ∀ i : Fin 2, IsClosed (crmSets U i) := by
    intro i; fin_cases i
    · exact prodSet_isClosed hU_cl
    · exact diagSet_isClosed
  have hC_cvx : ∀ i : Fin 2, Convex ℝ (crmSets U i) := by
    intro i; fin_cases i
    · exact prodSet_convex hU_cvx
    · exact diagSet_convex
  have hC_ne : (interSet (crmSets U)).Nonempty :=
    let ⟨s, hs⟩ := hS_ne; ⟨diagVec m s, diagVec_mem_interSet_crmSets hs⟩
  have hα_mem : ∀ k, 0 ≤ α k ∧ α k ≤ 1 := fun k => ⟨le_of_lt (hα.pos k), hα.le_one k⟩
  have hdec_on := crmOp_localDecreaseOn hU_cl hU_cvx hS_ne
  have hdec : ∀ k, ∀ s ∈ interSet (crmSets U),
      ‖crmOp U (halpernIter (crmOp U) α (diagVec m x₀) k) - s‖ ^ 2 ≤
        ‖halpernIter (crmOp U) α (diagVec m x₀) k - s‖ ^ 2 -
          1 * (maxViolation (crmSets U) (halpernIter (crmOp U) α (diagVec m x₀) k)) ^ 2 :=
    fun k s hs => hdec_on.2 s hs _ (halpernCRM_mem_diag hU_cl hU_cvx hS_ne hα_mem x₀ k)
  have ⟨s, hs⟩ := hC_ne
  have hK : IsCompact (Metric.closedBall s ‖diagVec m x₀ - s‖) :=
    isCompact_closedBall s ‖diagVec m x₀ - s‖
  obtain ⟨c, hc1, hγ0, hγ1, _, hbound⟩ := hreg.errorBoundOn_ge_one hK
  have heb : ∀ k, distToInter (crmSets U) (halpernIter (crmOp U) α (diagVec m x₀) k) ≤
      c * (maxViolation (crmSets U) (halpernIter (crmOp U) α (diagVec m x₀) k)) ^ γ := by
    intro k
    apply hbound
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact halpernSeq_norm_sub_le zero_le_one hα_mem hdec hs k
  have hbigO_prod := halpernSeq_norm_isBigO hC_cl hC_cvx hC_ne hα zero_lt_one le_rfl hdec
    hγ0 hγ1 hc1 heb
  rw [metricProj_interSet_crmSets_diagVec hU_cl hU_cvx hS_ne x₀] at hbigO_prod
  -- Compare ‖(z_k)_0 - P_S x₀‖ ≤ ‖z_k - diagVec m (P_S x₀)‖
  have hle : (fun k => ‖halpernCRMRecovered U α x₀ k - metricProj (interSet U) x₀‖) =O[atTop]
      (fun k => ‖halpernIter (crmOp U) α (diagVec m x₀) k -
        diagVec m (metricProj (interSet U) x₀)‖) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, Filter.Eventually.of_forall (fun k => ?_)⟩
    rw [one_mul, Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (norm_nonneg _)]
    have hcomp := PiLp.norm_apply_le (p := 2)
      (halpernIter (crmOp U) α (diagVec m x₀) k - diagVec m (metricProj (interSet U) x₀))
      ⟨0, NeZero.pos m⟩
    simpa [halpernCRMRecovered] using hcomp
  exact hle.trans hbigO_prod

end CRMOperator

end Halpern
