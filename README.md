# The Quantum Monte Carlo Sign Problem Survives Every Single-Site Rotation in Frustrated Magnets

**Author:** Dave Goel  
**Version:** v1 (December 21, 2026, 20:36 UTC)  
**Zenodo DOI (v1):** https://doi.org/10.5281/zenodo.25504226  
**Zenodo Concept DOI (latest version):** https://doi.org/10.5281/zenodo.25504225  
**Timestamp Proofs:** [`timestamps/`](https://github.com/david44hello/paper_qmc_sign_problem_lower_bounds/tree/main/timestamps)  
**Rights:** All rights reserved.

## Abstract

The quantum Monte Carlo (QMC) sign problem is a central barrier to unbiased simulation of frustrated quantum magnets, chiral spin materials, and doped correlated fermions. Existing results establish worst-case NP-hardness for arbitrary spin glasses, binary decision complexity for exact stoquasticity, or topological and symmetry-protected obstructions, leaving open whether continuous single-site unitary rotations can drive the entrywise-comparison free-energy cost density `Δf(β, U) = f_β(H) − f_β(H_abs^(U))` to zero as `N → ∞` on canonical frustrated lattices. Here we prove uniform `N → ∞` thermodynamic lower bounds under single-site `SU(2)^N` rotations together with local matrix-norm and tensor-weight identities across fixed-size cluster and fermionic orbital unitary hierarchies. First, for arbitrary bilinear spin-1/2 coupling tensors `J_e` on any simple graph (isotropic Heisenberg, anisotropic XXZ/XYZ, and chiral Dzyaloshinskii–Moriya) and any `U ∈ SU(2)^N`, we prove a two-spin-flip singular-value interlacing floor `|(h_e^(U))_{00,11}| + |(h_e^(U))_{01,10}| ≥ (1/2) σ_min(J_e)`. Combining this with finite-cluster Anderson superadditivity and Peierls–Bogoliubov duality proves strictly positive `N → ∞` zero-temperature floors `c > 0` and finite-temperature guarantees `c − (ln 2)/β > 0` for `β > (ln 2)/c` (including `c ≥ 0.1158 J` on 2D triangular, `c ≥ 0.1849 J` on 3D pyrochlore, `c ≥ 0.0271 J` on 2D kagome, and `c ≥ 0.2627 J_1` on 2D `J_1–J_2` square at `J_2 = 0.65 J_1`; all 20 reported Anderson bounds certified via arbitrary-precision exact integer congruence), while explaining individual-bond two-flip cancellation on rank-deficient XY and Kitaev bonds. Second, for arbitrary fixed-size `r`-site clusters under `∏_c U(2^{r_c})`, we prove an exact multi-bond Bloch–Gram two-cluster-flip Frobenius identity separating vertex-disjoint matchings (with a single-bond Schatten-1/ℓ₁ floor `≥ (1/8)|J_ab|` and a `Z_3`-DFT witness `(2√5 + √2)/24 < 1/4`) from shared-vertex two-dimer fans (`Z_3`-DFT witnesses `1/12 < 1/8` and `1/6 < 3/16`, bounded `≥ (1/16) J^2` by singlet nullification). Third, for repulsive Hubbard models under `U(M) × U(M)`, we prove exact interaction-tensor inverse-participation-ratio (IPR) identities and show via a `2 × 2` `IPR = 1/2` sign-free construction (alongside conditional Shastry–Sutherland dimer collapse) that positive off-diagonal norms do not alone imply `Δf > 0`, while delineating the boundary with centered Hirsch charge-channel and non-worldline auxiliary-field/Meron representations.

## Summary of Certified Thermodynamic Floors (Single-Site `SU(2)^N`)

| Lattice | Model | Anderson Motif | Certified Floor `Δf_min^(1)/J ≥` | Finite-`T` Guarantee |
| :--- | :--- | :--- | :---: | :---: |
| 2D Triangular (`z = 6`) | Heisenberg | 7-site star | `0.1158` | `βJ > 5.99` |
| 3D Pyrochlore (`z = 6`) | Heisenberg | 7-site double-tetrahedron | `0.1849` | `βJ > 3.75` |
| 2D Kagome (`z = 4`) | Heisenberg | 12-site Star of David | `0.0271` | `βJ > 25.58` |
| 2D `J_1–J_2` Square | `J_2/J_1 = 0.65` | 9-site `3 × 3` block | `0.2627` | `βJ_1 > 2.64` |

All 20 Anderson cluster lower bounds (spanning Heisenberg, anisotropic XXZ/XYZ, chiral Dzyaloshinskii–Moriya, and `J_1–J_2` couplings) are listed in Table 1 and Appendix A of the manuscript.

## Files in This Repository

- `qmc_sign_problem_lower_bounds_v1.pdf` — Compiled preprint (US Letter, 23 pages).
- `qmc_sign_problem_lower_bounds_v1.tex` — LaTeX source (`amsart`).
- `references.bib` — BibTeX bibliography.
- `figures/` — Vector PDF figures (`fig1`–`fig4`).
- `timestamps/` — Independent RFC 3161 and OpenTimestamps cryptographic proofs.

## Formalization Status

Lean 4 formalization forthcoming.

## Public Chronology (UTC)

- **2026-12-21, 20:34 UTC** — v1 (GitHub): Full PDF and LaTeX source posted publicly (`https://github.com/david44hello/paper_qmc_sign_problem_lower_bounds/tree/v1`).
- **2026-12-21, 20:36 UTC** — v1 (Zenodo / DataCite DOI): Registered `doi:10.5281/zenodo.25504226` (latest version at `doi:10.5281/zenodo.25504225`).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-21 20:39:11 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981106** (`2026-12-21 21:48:21 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
