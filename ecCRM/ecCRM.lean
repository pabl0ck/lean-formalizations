import ecCRM.Basic
import ecCRM.Convergence
import ecCRM.Superlinear

/-!
# Formalization of *Deep Centralization for the Circumcentered Reflection Method* (`ecCRM`)

Root module re-exporting the complete formalization of Barros (`ecCRM/manuscript.tex`):
* `Common.Projections`, `Common.Circumcenter`, `Common.Fejer`:
  Proposition 1 (Fejér monotonicity, R-linear and superlinear transfer), Lemma 2 (Behling et al.
  Lemma 2.3), and Slater interiority → local Lipschitz error bound.
* `ecCRM.Basic`: Lemma 1 (centralization procedure), Definitions 4–5, Remark 1 (admissible kernels
  `P_Y`, `P_Y ∘ P_X`, `P_Y ∘ P_X ∘ P_Y`), and Lemma 3 (decrease by feasibility gap).
* `ecCRM.Convergence`: Theorem 1 (global convergence), Definition 6, Lemmas 4–5, Theorem 2
  (R-linear & Q-linear convergence), and Remark 2 (strict rate improvements over `β_cCRM`).
* `ecCRM.Superlinear`: Self-contained `C¹` geometry (`supporting_eq_tangent_near`), Lemma 6
  (`c1_tangency_limit`), Lemma 7 (`pcrm_superlinear_seq`), Theorem 3 (superlinear by
  `Im(T) ⊆ P_Y(X)`), and Theorem 4 (superlinear by vanishing step sizes `α_k → 0`).
-/
