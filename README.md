# The Quantum Monte Carlo Sign Problem Survives Every Single-Site Rotation in Frustrated Magnets

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-23)  
**Permanent record:** https://mathpreprints.org/GGJCF.BYJZP  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25563872  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25504225

## Abstract

The quantum Monte Carlo (QMC) sign problem is a central barrier to unbiased simulation of frustrated quantum magnets, chiral spin materials, and doped correlated fermions. Existing results establish worst-case NP-hardness for arbitrary spin glasses, binary decision complexity for exact stoquasticity, or topological and symmetry-protected obstructions, leaving open whether continuous single-site unitary rotations can drive the entrywise-comparison free-energy cost density Delta f(beta, U) = f_beta(H) - f_beta(H_abs^(U)) to zero as N -> infinity on canonical frustrated lattices. Here we prove uniform N -> infinity thermodynamic lower bounds under single-site SU(2)^N rotations together with local matrix-norm and tensor-weight identities across fixed-size cluster and fermionic orbital unitary hierarchies. First, for arbitrary bilinear spin-1/2 coupling tensors J_e on any simple graph (isotropic Heisenberg, anisotropic XXZ/XYZ, and chiral Dzyaloshinskii-Moriya) and any U in SU(2)^N, we prove a two-spin-flip singular-value interlacing floor |(h_e^(U))_{00,11}| + |(h_e^(U))_{01,10}| >= (1/2) sigma_min(J_e). Combining this with finite-cluster Anderson superadditivity and Peierls-Bogoliubov duality proves strictly positive N -> infinity zero-temperature floors c > 0 and finite-temperature guarantees c - (ln 2)/beta > 0 for beta > (ln 2)/c (including, for Heisenberg couplings, c >= 0.1158 J on 2D triangular, c >= 0.1849 J on 3D pyrochlore, c >= 0.0271 J on 2D kagome, and c >= 0.2627 J_1 on 2D J_1-J_2 square at J_2 = 0.65 J_1; all 20 reported Anderson bounds certified via exact integer congruence), while explaining individual-bond two-flip cancellation on rank-deficient XY and Kitaev bonds. Second, for arbitrary fixed-size r-site clusters with Heisenberg bonds between them, under prod_c U(2^{r_c}), we prove an exact multi-bond Bloch-Gram two-cluster-flip Frobenius identity separating vertex-disjoint matchings (with a single-bond Schatten-1/l_1 floor >= (1/8)|J_ab| and a Z_3-DFT witness (2 sqrt(5) + sqrt(2))/24 < 1/4) from shared-vertex two-dimer fans (Z_3-DFT witnesses 1/12 < 1/8 and 1/6 < 3/16, bounded >= (1/16) J^2 by singlet nullification). Third, for repulsive Hubbard models under U(M) x U(M), we prove exact interaction-tensor inverse-participation-ratio (IPR) identities and show via a 2x2 IPR = 1/2 sign-free construction (alongside conditional Shastry-Sutherland dimer collapse) that positive off-diagonal norms do not alone imply Delta f > 0, while delineating the boundary with centered Hirsch charge-channel and non-worldline auxiliary-field/Meron representations.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_qmc_sign_problem_lower_bounds/tree/v2/lean. Lemma 1, Theorems 1–6 and all 20 rows of Table 1 are proved from Mathlib using only Lean's three standard axioms, with no step of this paper and no result of the literature assumed. Their main parts, stated as 32 theorems, are checked with lake comparator using nanoda 0.4.32 (Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-23-000133&version=1). Not formalized: the numerical benchmarks, the reference energies in Table 1, and the bounds for other weights, motifs and bond directions in its caption and in Appendix A.

## Contents

- `paper/qmc_sign_problem_lower_bounds_v2.pdf`: the paper (v2, 23 pages).
- `paper/qmc_sign_problem_lower_bounds_v2.tex`: its LaTeX source.
- `paper/figures/fig1_su2_anisotropic_and_j1j2.pdf, paper/figures/fig4_thermodynamic_scaling_and_boundary.pdf, paper/figures/fig2_cluster_su4_shastry_sutherland.pdf, paper/figures/fig3_hubbard_orbital_ipr_duality.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_qmc_sign_problem_lower_bounds/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_qmc_sign_problem_lower_bounds/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-21 20:39:11 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981106** (`2026-12-21 21:48:21 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_qmc_sign_problem_lower_bounds/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_qmc_sign_problem_lower_bounds/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 12:20:26 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981310** (`2026-12-23 13:40:58 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
