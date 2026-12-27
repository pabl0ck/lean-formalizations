import PCRM.FSPM
import PCRM.PCRM

/-!
# Formalization of *Parallelizing the Circumcentered-Reflection Method* (`PCRM`)

Root module re-exporting the complete formalization of Barros, Behling, Guigues & Santos:
* `Common.Projections`, `Common.Affine`, `Common.Circumcenter`:
  Propositions 1, 2, Lemma 3, Proposition 4 (global affine error bound), four-point identity.
* `PCRM.FSPM`: Lemmas 5–6, Theorem 7 (linear convergence of F-SPM), contraction factor `q_F`.
* `PCRM.PCRM`: Gram linear system characterization, one-step convergence for hyperplanes,
  Lemmas 8–12, Theorem 13 (linear convergence of P-CRM), Proposition 14 (dominance `q_P ≤ q_F`),
  and the local-decrease bridge to `Halpern`.
-/
