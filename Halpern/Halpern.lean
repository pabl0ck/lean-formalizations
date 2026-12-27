import Halpern.Projections
import Halpern.Preliminaries
import Halpern.Sequences
import Halpern.Convergence
import Halpern.Operators.MAP
import Halpern.Operators.Cimmino
import Halpern.Operators.ThreePM
import Halpern.Operators.A3PM
import Halpern.Operators.SCCRM
import Halpern.Operators.CRM

/-!
# Formalization of "New operator designs for Halpern iterations with explicit rates under Hölder error bounds"

Lean 4 + Mathlib formalization of the paper by Pablo Barros, Vincent Guigues, Roger Behling,
and Luiz-Rafael Santos (`barros-mcom.tex`).

## Module overview

* `Halpern.Projections`: Metric projections onto closed convex sets, **Proposition 2.2**
  (Pythagorean inequality), convexity of distance to a convex set, and exact distances to
  supporting halfspaces and hyperplanes.
* `Halpern.Preliminaries`: **Lemma 2.1** (`δ(z_k) → 0 ⟹ 𝔇(z_k) → 0`), **Assumption 2.3**
  (local decrease property), **Lemma 2.6** (`Fix(T) = S`), **Definition 2.7** (`γ`-Hölder
  regularity), and **Lemma 2.8** (Hölder-EB induced contraction).
* `Halpern.Sequences`: **Assumption 2.10** (stepsize conditions), **Lemma 2.11** (stepsize
  properties (i)–(iii)), **Lemma 2.12** (Xu's scalar sequence lemma), **Lemma 2.13**
  (nonlinear order recursion) with **Remark 2.14** (tightness), and **Lemma 3.1**.
* `Halpern.Convergence`: **Theorem 3.2** (global strong convergence to `P_S(x₀)`),
  **Theorem 3.3** (explicit distance rate `O(α_k^{γ/(2-γ)})`), **Theorem 3.4** (explicit
  norm-error rate `O(α_k^{γ/(4-2γ)})`), **Corollary 3.5** (linear regularity / Slater case
  `γ = 1`), **Corollary 3.6** (harmonic stepsizes and iteration complexity), **Remark 3.7**
  (optimal harmonic parameter `μ_* = 2 - γ`), and the time-varying operator extension.
* `Halpern.Operators.MAP`: **Section 4.1** (Method of Alternating Projections, `c₀ = 1/m`).
* `Halpern.Operators.Cimmino`: **Section 4.2** (Cimmino's method, `c₀ = 1/m`).
* `Halpern.Operators.ThreePM`: **Section 4.3** (3PM, `c₀ = 1`).
* `Halpern.Operators.A3PM`: **Section 4.4** (A3PM, `c₀ = (1 - ε)^4`, including a
  self-contained proof of `[Barros3pm, Lemma 3.2]`).
* `Halpern.Operators.SCCRM`: **Section 4.5** (SCCRM, `c₀ = 1 / (4(m - 1))`, including
  self-contained proofs of Lemmas 2.4 and 2.5 of Behling et al. 2024).
* `Halpern.Operators.CRM`: **Section 4.6** (CRM in product space, `c₀ = 1` on the diagonal,
  including self-contained proofs of Lemmas 3 and 5 of Behling et al. 2021).
-/
