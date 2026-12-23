# Kernel axiom audit

Lean reported dependencies for 58 distinct declarations in 54 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `SignFloor.bloch_eq_one_product` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `SignFloor.bloch_gram_bounds` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `SignFloor.bloch_lt_one` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `SignFloor.cluster_pair_unique` | 24 | None |
| `SignFloor.cluster_phase` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `SignFloor.gram_not_symmetric` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `SignFloor.lemma_1_i` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `SignFloor.lemma_1_ii` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `SignFloor.lemma_1_iii` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `SignFloor.table_1` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `SignFloor.table_1_temperatures` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `SignFloor.table_1_tori` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `SignFloor.theorem_1_example` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `SignFloor.theorem_1_i` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `SignFloor.theorem_1_ii` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `SignFloor.theorem_1_ii_equality` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `SignFloor.theorem_1_iii_cancellation` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `SignFloor.theorem_1_iii_conjugation` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `SignFloor.theorem_1_iii_dm` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `SignFloor.theorem_1_iii_heisenberg` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `SignFloor.theorem_1_iii_rank` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `SignFloor.theorem_1_iii_xyz` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `SignFloor.theorem_2_example` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `SignFloor.theorem_2_i` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `SignFloor.theorem_2_ii` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `SignFloor.theorem_2_ii_limit` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `SignFloor.theorem_2_iii` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `SignFloor.theorem_3_i` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `SignFloor.theorem_3_ii` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `SignFloor.theorem_3_iii` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `SignFloor.theorem_3_iv` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `SignFloor.theorem_3_iv_bell` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `SignFloor.theorem_3_iv_controlled` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `SignFloor.theorem_3_iv_fourier` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `SignFloor.theorem_3_iv_zero_gram` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `SignFloor.theorem_3_v_bases` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `SignFloor.theorem_3_v_concurrence` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `SignFloor.theorem_3_v_dimers` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `SignFloor.theorem_3_v_two_dimers` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `SignFloor.theorem_4_i` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `SignFloor.theorem_4_ii` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `SignFloor.theorem_4_iii` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `SignFloor.theorem_4_iii_star` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `SignFloor.theorem_4_iv` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `SignFloor.theorem_4_iv_square` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `SignFloor.theorem_4_participation` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `SignFloor.theorem_4_rotation` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `SignFloor.theorem_5_binary` | 48 | `Classical.choice`, `Quot.sound`, `propext` |
| `SignFloor.theorem_5_binary_coupling` | 48 | `Classical.choice`, `Quot.sound`, `propext` |
| `SignFloor.theorem_5_bipartite` | 51 | `Classical.choice`, `Quot.sound`, `propext` |
| `SignFloor.theorem_5_cost` | 50 | `Classical.choice`, `Quot.sound`, `propext` |
| `SignFloor.theorem_5_interaction` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `SignFloor.theorem_5_limit` | 49 | `Classical.choice`, `Quot.sound`, `propext` |
| `SignFloor.theorem_5_slices` | 47 | `Classical.choice`, `Quot.sound`, `propext` |
| `SignFloor.theorem_6_i` | 52 | `Classical.choice`, `Quot.sound`, `propext` |
| `SignFloor.theorem_6_i_operator_norm` | 53 | `Classical.choice`, `Quot.sound`, `propext` |
| `SignFloor.theorem_6_ii` | 54 | `Classical.choice`, `Quot.sound`, `propext` |
| `SignFloor.theorem_6_ii_cancellation` | 55 | `Classical.choice`, `Quot.sound`, `propext` |
