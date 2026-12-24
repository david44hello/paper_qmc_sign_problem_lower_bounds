<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-23-000133](https://palomar-registry.org/entry?id=PALOMAR-2026-12-23-000133&version=1).**

The formalized main theorems are proved using only Lean's three standard axioms, with no external results assumed (scope exceptions listed below).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 23, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_qmc_sign_problem_lower_bounds/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization: The Quantum Monte Carlo Sign Problem Survives Every Single-Site Rotation in Frustrated Magnets

This folder proves Lemma 1, Theorems 1 to 6 and Table 1 of the paper. The statements are about actual matrices: spin Hamiltonians on finite graphs and periodic lattices, and fermion operators on the Fock space.

- **Theorem 1, Lemma 1 and Theorem 2** (single-site rotations): proved.
- **Table 1** (twenty floors on four lattices): proved, with exact certificates for the clusters.
- **Theorem 3** (rotations of clusters): proved.
- **Theorem 4 and Theorem 5** (Hubbard model): proved. The free energies in Theorem 5 are for real symmetric hopping matrices.
- **Theorem 6** (families of Hamiltonians): proved.

No theorem has a published result or a step of the paper as a hypothesis. All proofs use only Lean's three standard axioms. Not formalized are the numerical benchmarks of the paper, the last column of Table 1 and a few parts of its caption and of Appendix A. The last point of “Differences from version 1 of the paper” in [WHAT_TO_READ.md](WHAT_TO_READ.md) lists them all.

The one file with open proofs is `RegistryChallenge.lean`. It states the 32 compared theorems for an independent check with `lake comparator`. The scope of each statement is in `CLAIM_MAP.tsv` and [AUDIT_NOTES.md](AUDIT_NOTES.md). Start with [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to check it

Install Lean 4 with `elan` and run, in this folder:

```bash
./scripts/check.sh
```

The script scans the sources, builds the library and `RegistrySolution`, and compares the axiom reports of the declarations in `CLAIM_MAP.tsv` with `AUDIT.md`. The certificate for the kagome lattice takes several minutes and about 24 GB of memory. The script does not build `RegistryChallenge`. The comparator checks that file separately.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
