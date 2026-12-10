# Formal results for the effective Grunwald problem

This Lean library proves three obstruction reductions from Dave Goel’s *The Grunwald Problem Has Near-Minimal Solutions for a Large Class of Solvable Groups*, version 1.33.

| Printed result | Unconditional result checked by the Comparator |
| --- | --- |
| Remark 4.4(a,c) | For a finite group with cyclic Sylow p-subgroup, a class in first group cohomology over a characteristic-p field is zero exactly when a cocycle is principal at one Sylow generator. |
| Lemma 6.1 | For a direct product with an abelian factor, twisting the contragredient representation by a nontrivial character on that factor makes both first and second group cohomology vanish. |
| Theorem 6.4, Step 2 | A functional that vanishes on the kernel of restriction to a space of linear maps is a sum of at most the smaller of the source and target dimensions in paired evaluations. |

The supporting library proves the cyclotomic vanishing on the Galois group of the compositum itself, using the action on a primitive root of unity. It also constructs the cyclic lift for the tame group presentation in Lemma 7.1 and proves the two numerical estimates used to iterate the log-discriminant bound in Theorem 8.1.

The isolated **UNREFEREED** companion records the two inputs in Theorem 2.1 as explicit hypotheses. It derives the zero bound for an entire factor from ERH and a uniform discriminant-to-epsilon bound for quotients of class-group torsion from the five-exponential estimate. The paper’s construction of global extensions, choice of auxiliary primes and arithmetic proof of the individual layer estimates remain outside the formalization.

With the pinned Lean and Mathlib v4.35.0, run `scripts/check.sh` to build and audit all named declarations (`PrintAxioms.lean` and `SupportingAxioms.lean`). Run `lake comparator --config=comparator.json` for the three standalone targets. `RegistryChallenge.lean` (67 lines) is statement-side Comparator scaffolding containing three deliberate `sorry` placeholders; all proof modules (`Grunwald.lean`, `Grunwald/*`, `RegistrySolution.lean`) have zero `sorry` and zero custom axioms. [Proof guide](WHAT_TO_READ.md) · [Claim map](CLAIM_MAP.tsv) · [Proof notes](AUDIT_NOTES.md)

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
