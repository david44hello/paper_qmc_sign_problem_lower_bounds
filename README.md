# The Quantum Monte Carlo Sign Problem Survives Every Single-Site Rotation in Frustrated Magnets

Lean 4 formalization of the theorems of the paper with this title by Dave Goel ([doi:10.5281/zenodo.25504225](https://doi.org/10.5281/zenodo.25504225)).

The paper measures the sign problem of a Hamiltonian $`H`$ in a basis $`U`$ by one comparison: every off-diagonal entry of $`U^\dagger H U`$ is replaced by its negative modulus, as in a quantum Monte Carlo simulation that samples the absolute values of the weights. The free energy per site that this costs, $`\Delta f(\beta, U) \ge 0`$, is the quantity that the theorems study. They bound it from below for all rotations of the single spins, in finite systems and in the thermodynamic limit, and they describe what rotations of clusters and of fermionic orbitals can do.

All statements are proved from Mathlib. No theorem has a published result or a step of the paper as a hypothesis, and all proofs use only Lean's three standard axioms.

## What is compared

`lean/RegistryChallenge.lean` has the definitions and 32 theorems. It imports Mathlib only. The library in `lean/SignFloor/` proves the theorems, and `lean/RegistrySolution.lean` collects them.

1. **One bond** (Theorem 1). For every real $`3 \times 3`$ coupling tensor $`J`$ and every single-site rotation, the moduli of the two entries that flip both spins of the bond add up to at least $`\sigma_{\min}(J)/2`$. The two identities behind this, the case of equality, the usual spin models and the cancellation for tensors of rank at most two are included.
2. **Floors for the cost** (Lemma 1 and Theorem 2). At temperature zero the least cost over all single-site rotations is at least $`e_0(H) + \bar\sigma(H)/4`$. At inverse temperature $`\beta`$ it is at least this number minus $`\ln 2/\beta`$. If the Hamiltonians are sums of Hermitian cluster terms, the sum of the least eigenvalues of these terms, divided by the number of sites, can take the place of $`e_0(H)`$. Common lower bounds for this number and for $`\bar\sigma`$ along a sequence of systems then give floors in the thermodynamic limit.
3. **Four frustrated lattices** (Table 1): `table_1`. All twenty rows with the printed numbers, for example, for the Heisenberg model, $`0.1158\,J`$ on the triangular, $`0.1849\,J`$ on the pyrochlore and $`0.0271\,J`$ on the kagome lattice, and $`0.2627\,J_1`$ for the $`J_1`$–$`J_2`$ model on the square lattice at $`J_2 = 0.65\,J_1`$. The ground energies of the clusters are bounded by exact integer certificates that Lean's kernel checks.
4. **Rotations of clusters** (Theorem 3). For Heisenberg bonds between two clusters: an exact identity for the weight of the entries that change both clusters, its lower bounds for matchings, two examples of bonds with a common site below that bound, the floor $`|J|/8`$ for the normalized trace norm of a single bond, and the product of singlets as an eigenvector of orthogonal dimers.
5. **Rotations of orbitals** (Theorem 4). For the Hubbard model the weight of the off-diagonal interaction is at least $`U^2 M (1 - \min(\mathrm{IPR}(u), \mathrm{IPR}(v)))`$. On the cycle of four sites with hopping $`-t`$, $`t \ge 0`$, and $`U \ge 0`$ there are orbitals with inverse participation ratio $`1/2`$ and no sign problem.
6. **Auxiliary fields** (Theorem 5). For real hopping and $`U \ge 0`$, in the limit of many slices, the modulus of the weight of the charge field gives the partition function of the attractive Hubbard model at the same chemical potential.
7. **Families of Hamiltonians** (Theorem 6). For Hermitian $`H_0`$, $`H_1`$ and $`H(g) = H_0 + g H_1`$, the infimum of the costs at temperature zero over a group of unitaries is Lipschitz in $`g`$. A cusp of the ground energy passes to it if the supremum of the comparison energies has a smaller jump of its slope there, for example if it is differentiable.

The reading guide in the [`lean` folder](lean/README.md) explains the definitions, the proofs and the differences from the paper. The numerical benchmarks of the paper and the last column of Table 1, which compares with published energies, are not part of the formalization.

## Check it

```bash
cd lean
./scripts/check.sh
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
