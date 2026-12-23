# Local control and repeated writes

Pure translations of one unknown integer under static additions and controlled sign reversals form a recursively specified additive subgroup. In a six-bit example a head reads any two binary linear forms. The least positive all-ones write multipliers are 16 for static additions, 4 with conditional sign changes, and 1 with bidirectional unit shears and a second unknown integer restored.

The three architectures see the same binary linear forms. A flip commutator multiplies a translation by twice a test. A shear commutator transfers the translation to another register multiplied by the test. Summing over branches gives the obstructions, and parity expansions and actual inverse words attain the bounds. The second register is a distinct resource in the last architecture.

## Statement and scope

The measured resource is the number of repeated writes to one register with arbitrary finite correction length. The general result is the recursive single-register closure for a specified translation subgroup and Boolean tests. Its product expansion, the general two-register characterization, the infinite-rectangle counterexample and arbitrary window classifications are outside the recorded declarations.

- Proposition 1, single-register recursive closure → `LocalWords.closure`
- Section 2, Theorem 2, all three minima → `Six.least_multipliers`

Read Challenge.lean first. Each intentional statement placeholder there is assigned to a proof in Solution.lean. The files are separate modules. They must not be imported together. The proof file contains no placeholders or custom axioms.

## Reproduce

Use Git, Elan and the exact toolchain in lean-toolchain. From this directory run

~~~sh
lake exe cache get Mathlib.Tactic.Ring Mathlib.Tactic.Linarith Mathlib.Algebra.Group.Subgroup.Basic Mathlib.Algebra.Ring.Pi Mathlib.GroupTheory.Index Mathlib.Data.ZMod.Basic Mathlib.Algebra.BigOperators.Ring.Finset
lake build
~~~

The cache command fetches the necessary Mathlib modules. Lake builds both targets and reports the expected statement placeholders only in Challenge. For independent comparison on Linux with bubblewrap available, follow the [starter verification script at the recorded revision](https://github.com/PalomarRegistry/PalomarTemplate/blob/40509cb5b9a2721d6b662ad4f44dcb59e1b7d3b6/scripts/verify-comparator.sh) in a clean checkout. It adds the bundled NanoDa and con-ron kernels to the local verifier configuration. Local testing on Windows used separate compilation and export, followed by a statement comparison, an axiom check and all three kernels without Linux isolation. No registry verification is claimed.

## Mathematical background

- OpenAI model, [Arithmetic tensor geometry (11 December 2026)](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/README.md). Inspiration for arithmetic restrictions and operational costs; the Lean statements do not assume its theorems.

- Chandler, David B., Sin, Peter, Xiang, Qing. [The invariant factors of the incidence matrices of points and subspaces in PG(n,q) and AG(n,q)](https://arxiv.org/abs/math/0312506).

The source note and its fingerprint, the exact proof mapping and the review record are in formalization.yaml. The configuration follows [PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate/tree/40509cb5b9a2721d6b662ad4f44dcb59e1b7d3b6) under its own [Apache-2.0 terms](https://github.com/PalomarRegistry/PalomarTemplate/blob/40509cb5b9a2721d6b662ad4f44dcb59e1b7d3b6/LICENSE). The Lean repository is licensed under Apache-2.0. The standalone manuscript is not included in this repository or covered by that license. Bo Zhou ([ORCID](https://orcid.org/0009-0002-2407-244X)), Shanghai Jiao Tong University, initiated and directed the broader research and coordinated the exploration. Astra agents materially contributed to problem formulation, derivations, examples, formal proofs, literature searches and writing. The review is AI-led and machine-checked; no independent full human proof review or journal review is claimed.
