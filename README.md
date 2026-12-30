# The Quantum Sign Problem Stays Exponential in Four Cold Frustrated Magnets, However You Rotate Each Spin

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-30)  
**Permanent record:** https://mathpreprints.org/GGJCF.BYJZP  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25774407  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25504225  
**Hexagon Math:** https://hexagonmath.org/2612.06697

## Abstract

World-line quantum Monte Carlo simulations of frustrated magnets suffer from the sign problem: in the usual bases some configuration weights are negative, and the average sign decays exponentially with the number of spins. Although a suitable rotation of each single spin removes the signs completely in some models, it was open whether such rotations can stop the exponential decay on large frustrated lattices. We prove that they cannot, at low temperature and without a magnetic field, for the nearest-neighbor spin-1/2 Heisenberg antiferromagnet on large periodic triangular, kagome and pyrochlore lattices, and also on the square lattice with a next-nearest-neighbor coupling between 0.27 and 1.81 times the nearest-neighbor one. On the triangular lattice at zero temperature, the free-energy cost per spin that drives this decay is at least 0.1158 times the exchange coupling, and similar bounds hold for some anisotropic couplings and with some added Dzyaloshinskii-Moriya terms. By contrast, rotations of larger clusters of spins, or of the orbitals in the Hubbard model, can remove the signs in some cases.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_qmc_sign_problem_lower_bounds/tree/main/lean . Lemma 1, Theorems 1–6 and all 20 rows of Table 1 are proved from Mathlib using only Lean's three standard axioms, with no step of this paper and no result of the literature assumed. Their main parts, stated as 32 theorems, are checked with lake comparator using nanoda 0.4.32; Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-23-000133&version=1 . The Main Theorem follows from Theorem 2 and Table 1 by equation (1), except for its last sentence, which rests on Remark 2. Not formalized: Remark 2 (the floors between and beyond the rows of Table 1), Conjecture 1 and Open Questions 1–3, the numerical results, the reference energies in Table 1, and, in Appendix A, the bounds for other weights and bond directions and the relation between the two patterns of DM bonds.

Theorem numbers as in version 3 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_qmc_sign_problem_lower_bounds/

## Contents

- `paper/qmc_sign_problem_lower_bounds_v3.pdf`: the paper (v3, 30 pages).
- `paper/qmc_sign_problem_lower_bounds_v3.tex`: its LaTeX source.
- `paper/figures/fig_front_lattices.pdf, paper/figures/fig_front_j1j2.pdf, paper/figures/fig_energies.pdf, paper/figures/fig_clusters.pdf, paper/figures/fig_app_single.pdf, paper/figures/fig_app_cluster.pdf, paper/figures/fig_app_hubbard.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_qmc_sign_problem_lower_bounds/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_qmc_sign_problem_lower_bounds/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-21 20:39:11 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981106** (`2026-12-21 21:48:21 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_qmc_sign_problem_lower_bounds/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_qmc_sign_problem_lower_bounds/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 12:20:26 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981310** (`2026-12-23 13:40:58 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_qmc_sign_problem_lower_bounds/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_qmc_sign_problem_lower_bounds/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 01:45:07 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982237** (`2026-12-30 01:50:25 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
