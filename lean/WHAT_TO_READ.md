# What to read

This guide explains what the Lean files prove about *The Quantum Monte Carlo Sign Problem Survives Every Single-Site Rotation in Frustrated Magnets* and where to look.

## The short version

1. The theorems are in the folder `SignFloor/Paper`, one to four files for each theorem of the paper.
2. None of them assumes a published result or a step of the paper. Everything is proved from Mathlib with Lean's three standard axioms.
3. To trust the result you need to read `RegistryChallenge.lean`. This one file has every definition and the 32 compared statements, and it imports only Mathlib. Lean checks the rest. The definitions in the library are the same, in `SignFloor/Defs.lean`.

## The definitions

All definitions that the compared theorems use are in `SignFloor/Defs.lean`, in this order.

| Part | Content | Paper |
| --- | --- | --- |
| Spin models and comparison matrices | Spin operators as matrices in the computational basis, spin models on finite simple graphs, single-site rotations, the comparison matrix, free energies and costs | 2 |
| Families of Hamiltonians and groups of unitaries | Ground energies of $H_0 + g H_1$, the infimum of the costs over a group | Theorem 6 |
| Two clusters of spins, dimers | The entries that change two clusters, Bloch vectors, Gram matrices, the trace norm, the Fourier and the singlet-triplet basis of two spins | 4 |
| Fermions and the Hubbard model | Fermion operators by the Jordan–Wigner construction, the Hubbard Hamiltonian in rotated orbitals, the inverse participation ratio | 5 |
| Auxiliary fields | Partition functions with $L$ slices, the weight of the charge field | 5 |
| Periodic lattices, the lattices of Table 1 | Lattices given by finite integer data, their finite periodic quotients, clusters with weights, the predicate `TableRow` | 3, Appendix A |

Some conventions. A basis state of the sites `V` is a function `V → Fin 2`, and an operator is a complex matrix with these indices. Each edge of a graph is stored once, with a direction, because the coupling tensor need not be symmetric. `minEigenvalue H` is the infimum of the real spectrum. `optimalCost β H` and `optimalGroundCost H` are infima over all families of matrices in $SU(2)$, one for each site. `cost` and `groundCost` are per site. Lower limits are taken in the extended real numbers, so no boundedness is needed for them.

## The theorems

"Compared" means that the statement is also in `RegistryChallenge.lean`.

| Paper | Lean, in `SignFloor/Paper` | Compared |
| --- | --- | --- |
| Lemma 1 (i) | `lemma_1_i` | yes |
| Lemma 1 (ii), (iii) | `lemma_1_ii`, `lemma_1_iii` | no |
| Theorem 1 (i) | `theorem_1_i` | yes |
| Theorem 1 (ii) | `theorem_1_ii`, `theorem_1_ii_equality` | yes |
| Theorem 1 (iii) | `theorem_1_iii_heisenberg`, `theorem_1_iii_xyz`, `theorem_1_iii_dm`, `theorem_1_iii_cancellation` | yes |
| Theorem 1 (iii), complex conjugation, limits of the cancellation | `theorem_1_iii_conjugation`, `theorem_1_iii_rank` | no |
| Theorem 2 (i), (ii), (iii) | `theorem_2_i`, `theorem_2_ii`, `theorem_2_ii_limit`, `theorem_2_iii` | yes |
| Table 1 and the temperatures of the abstract | `table_1`, `table_1_tori`, `table_1_temperatures` | yes |
| Theorem 3 (i), (ii), (iii) | `theorem_3_i`, `theorem_3_ii`, `theorem_3_iii` | yes |
| Theorem 3 (iv), the floor and the Fourier basis | `theorem_3_iv`, `theorem_3_iv_fourier` | yes |
| Theorem 3 (iv), other bases | `theorem_3_iv_controlled`, `theorem_3_iv_zero_gram`, `theorem_3_iv_bell` | no |
| Theorem 3 (v), orthogonal dimers | `theorem_3_v_dimers` | yes |
| Theorem 3 (v), concurrence, bases of a dimer, two dimers | `theorem_3_v_concurrence`, `theorem_3_v_bases`, `theorem_3_v_two_dimers` | no |
| Theorem 4, the rotated Hamiltonian, (i), (ii), (iv) | `theorem_4_rotation`, `theorem_4_i`, `theorem_4_ii`, `theorem_4_iv`, `theorem_4_iv_square` | yes |
| Theorem 4 (iii), range of the participation ratio | `theorem_4_iii`, `theorem_4_iii_star`, `theorem_4_participation` | no |
| Theorem 5, Gaussian fields, the limit, the cost, bipartite lattices | `theorem_5_slices`, `theorem_5_limit`, `theorem_5_cost`, `theorem_5_bipartite` | yes |
| Theorem 5, the interaction and binary fields | `theorem_5_interaction`, `theorem_5_binary_coupling`, `theorem_5_binary` | no |
| Theorem 6 (i), (ii) | `theorem_6_i`, `theorem_6_ii` | yes |
| Theorem 6, the two remarks | `theorem_6_i_operator_norm`, `theorem_6_ii_cancellation` | no |

`CLAIM_MAP.tsv` has one line for each formalized claim, with its Lean name and its scope.

## Table 1

`TableRow K J e s f` contains what a row says about the lattice, its clusters and the floor. The last column compares with published energies and is not formalized. `K` is a lattice with its clusters and their weights, `J` gives the couplings, and `e`, `s` and `f` are the cluster bound, the bond sum and the floor.

- The clusters, translated over the lattice, cover every bond with total weight one, and the sum of the least eigenvalues of the clusters of a cell, divided by the number of its sites, is at least `e`.
- For every finite periodic lattice that does not identify cells at distance at most two in every coordinate (`IsLarge`), `e` is a lower bound for the ground energy per site, the bond sum per site is `s`, and the least cost at temperature zero is at least `f = e + s/4 > 0`.
- For every sequence of such lattices the lower limit of the least costs is at least `f` at temperature zero and `max(0, f - ln 2 / β)` at inverse temperature `β`.

`table_1_tori` shows that all tori with sides at least three satisfy `IsLarge`. `table_1` lists the twenty rows with the decimals of the paper. Couplings are in units of `J` or `J₁`.

**The certificates.** Let $B$ be the matrix of a cluster minus the claimed bound, multiplied by an integer that makes all entries integers. The files in `Certificate/Data` contain a lower triangular integer matrix $L$ for each cluster. `Certificate/Checker.lean` proves that $B$ is positive semidefinite if $S B - L L^T$ is diagonally dominant with nonnegative diagonal, where $S > 0$ is a scale. The kernel of Lean checks this condition with exact integers. The matrices $L$ were found with floating-point arithmetic and rounded, and nothing in the proof depends on how they were found.

- The clusters have 7, 9 or 12 spins. For 7 spins the full matrix with 128 states is used, and for a complex Hamiltonian the real matrix of twice the size (`Certificate/Dm.lean`).
- A Heisenberg cluster of $m$ spins has all its eigenvalues in the sector in which $m/2$ of them are down, rounded down. This is proved with the raising operator of the total spin (`Certificate/Casimir.lean`). So 9 spins need 126 states and the kagome cluster of 12 spins needs 924.
- One row of $L L^T$ is computed with one multiplication of a large natural number for each column. The order of the operations is chosen so that independent kernels are fast, too (`Certificate/Fast.lean`).

## How the proofs are organized

| Paper | Files |
| --- | --- |
| Section 2, Lemma 1 | `Tensor`, `Spectral`, `Gibbs`, `Domination`, `Paper/Lemma1` |
| Theorem 1 | `Rotation`, `TwoFlip`, `Singular`, `Attained`, `Special`, `Conjugation`, `Obstruct`, `Paper/Theorem1` |
| Theorem 2 | `Ceiling`, `Trial`, `Paper/Theorem2`, `Paper/Example2` |
| Table 1 | `Lattice`, `Certificate`, `Paper/Table1Lattice`, `Paper/Table1` |
| Theorem 3 | `Cluster`, `Paper/Theorem3`, `Paper/Theorem3Setup`, `Paper/Theorem3Trace`, `Paper/Theorem3Dimer` |
| Theorem 4 | `Fock`, `Paper/Theorem4`, `Paper/Theorem4Star`, `Paper/Theorem4Square` |
| Theorem 5 | `Trotter`, `Fock/Decoupling`, `Fock/Bipartite`, `Paper/Theorem5` |
| Theorem 6 | `Paper/Theorem6` |

## The proofs in outline

1. **One bond.** A rotation of two spins changes the coupling tensor to $O_1^T J O_2$. The two entries that flip both spins depend on its upper left $2 \times 2$ block, and the sum of their moduli is half the largest singular value of the block. A $2 \times 2$ block of a $3 \times 3$ matrix has a largest singular value of at least the smallest one of the matrix.
2. **The ceiling.** The uniform state is a trial state for the comparison matrix. Every bond contributes at least a quarter of its least singular value, for every rotation. At positive temperature the trial states are products $\bigotimes \frac12 (1 + p \sigma^x)$, and the Gibbs variational principle replaces the ground energy.
3. **The limit.** The least eigenvalue is superadditive, so the ground energy of a lattice is at least the sum over its clusters. If this sum per site and the bond sum per site have lower bounds that do not depend on the size, up to errors that tend to zero, step 2 gives a floor for the limit.
4. **Clusters.** The entries that change two clusters are written with the Pauli matrices rotated by the cluster unitaries. Their diagonal parts are the Bloch vectors, and the weight follows from the orthogonality of the Pauli matrices. The floor for the trace norm uses duality with two explicit witnesses.
5. **Orbitals.** A rotation of the orbitals is carried out by a unitary operator on the Fock space, which is constructed as the exponential of a quadratic operator. The identity for the weight is a computation with the interaction tensor.
6. **Auxiliary fields.** The exponential of the interaction at a site is an average over a Gaussian field. The trace of a product of exponentials of quadratic operators is a determinant (`Fock/Exponential.lean`). Complex conjugation reverses the field and turns the modulus of the weight into the weight of the model with the opposite sign of $U$. The limit of many slices is the product formula (`Trotter.lean`).
7. **Families.** Both ground energies are Lipschitz in the parameter, by the operator norm and by the Frobenius norm. One-sided derivatives of a difference are the differences of the one-sided derivatives.

## Differences from version 1 of the paper

- **Theorem 5** speaks of a real hopping matrix in version 1. The free energies, the cost and the bipartite case need a real *symmetric* one, and Lean assumes it there. The identities with finitely many slices hold for every real matrix.
- **Table 1** is about sufficiently large periodic lattices. Lean makes this precise with `IsLarge`. A large number of sites alone would not be enough, for example on a torus with sides 2 and $L$.
- **Theorem 2 (iii)** allows an error that tends to zero, in the bound for the clusters and in the bond sums. The cluster terms add up to the Hamiltonian exactly, so boundary terms are counted among them.
- **Theorem 6** does not need that the group of unitaries is compact.
- **The certificates** have the form $S B - L L^T$ diagonally dominant. The paper uses a congruence $C A C^\dagger$. Both show the same bounds.
- **Not formalized:** the numerical benchmarks of Section 6, the comparison with published ground energies in the last column of Table 1, the stronger published bounds for the pyrochlore lattice in the caption, the bounds from other cluster weights and the cluster energies for the other bond directions in Appendix A, and the exact value $-0.565$ for the pyrochlore cluster. Lean proves the printed bound $-0.5651$.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
