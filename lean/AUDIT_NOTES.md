# Notes on scope

## Inputs

No theorem has a hypothesis that is a published result or a step of the paper. The hypotheses are the data of the statements: Hermitian matrices, unitary rotations, positive temperature, and in Theorem 2 (iii) a decomposition into clusters with its bound. The project declares no axioms. Results that the paper cites, such as the superadditivity of the least eigenvalue, the Gibbs variational principle, the product formula and the trace formula for fermions, are proved here.

## Conventions

- A spin system with sites `V` has the basis `V → Fin 2`. Matrix entries are given with respect to this basis, and `spin i μ` is half a Pauli matrix at the site `i`.
- `SpinModel` is a finite graph without loops and without double edges. Each edge has one direction and one real `3 × 3` tensor. Each site has a field.
- `comparison H` keeps the diagonal and replaces every other entry by its negative modulus.
- `freeEnergy N β H` is `-ln (Re Tr e^{-β H}) / (β N)`. For Hermitian `H` the trace is real, and positive if there is at least one state. Elsewhere it is only a value of Lean: division by zero gives `0`, the logarithm of `0` is `0`, and the logarithm of a negative number is that of its modulus. So every theorem of the claim map about an energy, a free energy or a cost has at least one site, at least one state and, at positive temperature, `0 < β` in its hypotheses, or they follow from them. The lemmas `lemma_1_i_general` and `theorem_2_i_general` leave these conditions out, and outside this domain they are only algebraic statements.
- `minEigenvalue` is an infimum of the spectrum. For a Hermitian matrix with at least one state it is an eigenvalue.
- `familyCeiling` and `familyCost` are a supremum and an infimum over a group of unitaries. The theorems do not need that they are reached.
- `optimalCost` and `optimalGroundCost` are infima over all rotations. The costs are bounded below by zero (`lemma_1_i`), so these are real infima.
- `limUnder` in the definition of `fieldCost` is a real limit, because `theorem_5_limit` proves convergence.
- The integral in `modulusPartitionFunction` converges, because `theorem_5_slices` proves that the weight is integrable.
- `singularValue J k` counts from zero, in decreasing order.

## Reading Theorem 1

`pairSupport e` is the set of pairs of basis states that differ exactly at the two ends of `e`. In `theorem_1_ii` the matrix `h` is the bond term on two spins, rotated by the two matrices at the ends of the edge. The second clause says that its entries are the entries of the full rotated Hamiltonian on `pairSupport e`, with all other bonds and with arbitrary fields.

## Reading Theorem 2 and Table 1

`theorem_2_iii` allows any sequence of spin models. In the paper these are periodic lattices of growing size, and Lean does not need that the size grows. `table_1` is about the lattices of Appendix A. `Crystal.model` builds the finite periodic lattice from the integer data and a homomorphism from `ℤ^d` to a finite abelian group. The homomorphism need not be surjective. If it is not, the lattice consists of several copies.

## Reading Theorem 3

`flipPart J UA UB` is the part of the rotated coupling between two clusters whose entries change the states of both clusters. The clusters are arbitrary finite sets, and the unitary matrices act on all states of a cluster. In `theorem_3_v_dimers` the ground energies of both matrices are hypotheses of the last two clauses, as in the paper. The theorem does not decide for which couplings they hold.

## Reading Theorem 4 and Theorem 5

A mode is a site with a spin direction, spin up first. `InSector a b` fixes the numbers of particles with spin up and spin down. `orbitalHubbard` is the Hamiltonian in the new orbitals, and `theorem_4_rotation` proves that it is unitarily equivalent to the original one and keeps the particle numbers. The free energies of a sector are compared for Hermitian hopping, `M ≥ 1`, `β > 0` and at most `M` particles of each spin direction, so that the sector has a state. `theorem_4_iv` has a positive cost of the localized basis as a hypothesis. In Theorem 5 the hopping matrix is real. It is symmetric where free energies occur.

## What the theorems do not say

The floors are for single-site rotations and for the comparison of entries. They do not exclude other algorithms, for example those with auxiliary fields. The bounds in Theorem 3 (i) to (iv) and in Theorem 4 (i) and (ii) are for norms and weights of entries, not for free energies, and the example with four sites shows that a positive weight does not imply a positive cost.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
