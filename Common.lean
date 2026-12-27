import Common.Projections
import Common.Affine
import Common.Circumcenter
import Common.Fejer

/-!
# Shared Convex Feasibility & Projection Methods Library (`Common`)

Reusable Lean 4 + Mathlib infrastructure shared across the formalizations in
`Formalizations/` (`Halpern`, `ecCRM`, `PCRM`):

* `Common.Projections`: Metric projections, reflectors, Pythagorean inequality,
  segment invariance, supporting halfspace/hyperplane distances, constraint violations.
* `Common.Affine`: Affine projections/reflections (orthogonality, exact Pythagoras,
  reflection isometry, preservation of affine combinations, intersection invariance,
  and global Hoffman-type linear error bound for affine subspaces).
* `Common.Circumcenter`: 3-point and `(m + 1)`-point circumcenters, centralized points,
  parallel CRM operator `pcrmOp`, Behling–Bello-Cruz–Iusem–Santos (2024) Lemma 2.3, and
  Slater interiority implying a local Lipschitz error bound.
* `Common.Fejer`: Fejér monotonicity (global convergence, `‖z_k - z̄‖ ≤ 2 dist(z_k, S)`,
  Q-linear distance → R-linear iterates, and superlinear distance → superlinear iterates).
-/
