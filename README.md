# Cyclic Cohomology Obstruction Reductions and Evaluation Compression for the Effective Grunwald Problem — Lean 4 Formalization

**Author:** Dave Goel  
**Paper version:** v1.33 (December 10, 2026)  
**Paper:** *The Grunwald problem has near-minimal solutions for a large class of solvable groups* (37 pp.)  
**Paper DOI:** https://doi.org/10.5281/zenodo.25061440 (v1.33: https://doi.org/10.5281/zenodo.25061441)  
**Hexagon:** https://hexagonmath.org/2612.01093

## Scope of the Lean 4 Formalization

This branch carries the pure Apache-2.0 Lean 4.35.0 formalization of three unconditional
cohomological and linear-algebraic obstruction-reduction engines from *The Grunwald problem has
near-minimal solutions for a large class of solvable groups* (`v1.33`):

- **Three standalone unconditional Palomar Comparator targets (`lean/RegistryChallenge.lean`, 67
  lines, pure Mathlib, zero external hypotheses, `"definition_names": []`, 3 deliberate
  statement-side `sorry` placeholders):**
  1. **`Grunwald.cyclic_sylow_detection`** (**Remark 4.4(a,c)**): for a finite group `G` with cyclic
     Sylow `p`-subgroup `P = ⟨t⟩` and any `G`-representation `A` over a characteristic-`p` field,
     a `1`-cocycle represents `0 ∈ H¹(G, A)` if and only if it is principal at the generator `t`.
  2. **`Grunwald.cyclotomic_product_vanishing`** (**Lemma 6.1, direct-product representation**):
     for any `H`-representation `ρ` on `W` over a field `k` and nontrivial character `χ : Γ →* kˣ`
     of an abelian factor `Γ`, both `H¹(H × Γ, twistedDual ρ χ)` and `H²(H × Γ, twistedDual ρ χ)`
     vanish (`Subsingleton`).
  3. **`Grunwald.evaluation_compression`** (**Theorem 6.4, Step 2; also Theorem 4.5**): for a linear
     restriction map `res : X →ₗ[k] V →ₗ[k] W` with finite-dimensional `V, W`, a functional
     `ell : Dual k X` vanishes on `ker res` if and only if it is a sum of at most
     `min(dim V, dim W)` paired evaluations `∑ i, a i (res x (γ i))`.
- **Supporting unconditional modules (`lean/Grunwald/`):** prove `central_scalar_vanishing`,
  `compositum_restriction_bijective`, `compositum_twisted_vanishing`, and
  `cyclotomic_compositum_vanishing` (**Lemma 6.1**, disjoint Galois compositum specialization),
  `lift_tame_cyclic` (**Lemma 7.1**, tame group presentation cyclic lift), and `layer_recurrence`,
  `quasipolynomial_multiplier` (**Theorem 8.1**, numerical discriminant-growth iteration).
- **Isolated `UNREFEREED` companion (`lean/Grunwald/Companion/UNREFEREED.lean`, NEVER imported by
  `Grunwald.lean`, `RegistryChallenge.lean`, or `RegistrySolution.lean`):** states the announced
  Extended Riemann Hypothesis (`ExtendedRH`) and five-exponential class-group torsion estimate
  (`ClassTorsionEstimate`) as explicit named `Prop` interfaces (zero Lean axioms) and proves
  `zeros_of_entire_factor` (**Proposition 2.2**) and `torsion_quotient_epsilon` (**Theorem 2.1(2)**)
  conditionally.

All proof modules (`Grunwald.lean`, `Grunwald/*`, `RegistrySolution.lean`) build with **zero
`sorry`, zero custom Lean axioms, and zero `native_decide`**, depending strictly on Lean's three
standard axioms (`propext`, `Classical.choice`, `Quot.sound`). `lean/RegistryChallenge.lean` is
statement-side Comparator scaffolding containing three deliberate `sorry` placeholders.

**Not formalized in Lean:** Global Galois realization with prescribed local behavior (**Theorems A,
B, and C**), Chebotarev auxiliary-prime selection, profinite local Galois identification, and
arithmetic per-layer discriminant estimates.

## What is in this repository

- `lean/` — Lean 4.35.0 library (`Grunwald/`), isolated conditional companion
  (`Grunwald/Companion/`), standalone Palomar challenge and solution (`RegistryChallenge.lean`,
  `RegistrySolution.lean`), `comparator.json`, `formalization.yaml`, `PrintAxioms.lean`,
  `SupportingAxioms.lean`, claim map (`CLAIM_MAP.tsv`), proof notes (`AUDIT_NOTES.md`,
  `WHAT_TO_READ.md`), and verification script (`scripts/check.sh`).
- `.github/workflows/palomar-preflight.yml` — Palomar mechanical preflight workflow.
- `LICENSE`, `NOTICE` — Apache License, Version 2.0.

## License

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0. See `LICENSE` and `NOTICE`.
