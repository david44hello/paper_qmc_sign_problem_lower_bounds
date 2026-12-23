/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SignFloor.Cluster.Bases
public import SignFloor.Cluster.FourierBond
public import SignFloor.Cluster.WitnessNorm
public import SignFloor.Paper.Theorem3Setup

/-!
# Theorem 3, part (iv): trace norm and entry norm of a single bond
-/

@[expose] public section

open Matrix
open scoped Kronecker

namespace SignFloor

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- **Theorem 3 (iv), the floor.** Let `h` be the two-cluster part of a single bond `J S_a · S_b`
between clusters of any sizes with any cluster unitaries, and let `K = (1 - G_{a,a}) (1 - G_{b,b})`.
The normalized sum of the moduli of the entries of `h` is at least its normalized trace norm, which
is at least `|J| max(Tr K / 8, ‖K‖ / 4)`, and this is at least `|J| / 8`. The exchange witness is
Hermitian and unitary, and the operator norm of the Pauli witness of a real matrix `M` is the sum of
the singular values of `M`. -/
theorem theorem_3_iv {UA : Op A} {UB : Op B} (hA : UA ∈ unitaryGroup (Config A) ℂ)
    (hB : UB ∈ unitaryGroup (Config B) ℂ) (a : A) (b : B) (J : ℝ) :
    let h := flipPart (singleBond a b J) UA UB
    let d : ℝ := 2 ^ Fintype.card A * 2 ^ Fintype.card B
    let K := (1 - gram UA a a) * (1 - gram UB b b)
    singularValue K 0 = ‖toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) K‖ ∧
    1 / d * traceNorm h ≤ 1 / d * entryNorm h ∧
    |J| * max (1 / 8 * trace K) (1 / 4 * singularValue K 0) ≤ 1 / d * traceNorm h ∧
    1 / 8 * |J| ≤ |J| * max (1 / 8 * trace K) (1 / 4 * singularValue K 0) ∧
    (swapWitness UA UB a b).IsHermitian ∧ swapWitness UA UB a b * swapWitness UA UB a b = 1 ∧
    swapWitness UA UB a b ∈ unitaryGroup (Config A × Config B) ℂ ∧
    ∀ M : Matrix (Fin 3) (Fin 3) ℝ, opNorm (pauliWitness UA UB a b M)
      = singularValue M 0 + singularValue M 1 + singularValue M 2 := by
  intro h d K
  obtain ⟨h1, h2⟩ := swapWitness_involution hA hB a b
  refine ⟨singularValue_zero_eq_norm K,
    mul_le_mul_of_nonneg_left (traceNorm_le_entryNorm h) (by positivity),
    traceNorm_floor hA hB a b J, ?_, h1, h2, involution_unitary h1 h2,
    opNorm_pauliWitness hA hB a b⟩
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_max_left _ _)) (abs_nonneg J)
  have h3 : 1 ≤ trace K := gramProduct_trace_ge hA hB a b
  linarith

/-- **Theorem 3 (iv), controlled bases.** For controlled `SU(2)` rotations of the two sites the
matrix `h` joins each state only to the state with both sites flipped, so it splits into blocks of
two states, and its normalized trace norm is `|J| / 4`. -/
theorem theorem_3_iv_controlled {a : A} {b : B} {u : Config A → specialUnitaryGroup (Fin 2) ℂ}
    {v : Config B → specialUnitaryGroup (Fin 2) ℂ} (hu : IsControl a u) (hv : IsControl b v)
    (J : ℝ) :
    controlled a u ∈ unitaryGroup (Config A) ℂ ∧ controlled b v ∈ unitaryGroup (Config B) ℂ ∧
    (∀ p q, flipPart (singleBond a b J) (controlled a u) (controlled b v) p q ≠ 0 →
      q = (flipOne a p.1, flipOne b p.2)) ∧
    1 / (2 ^ Fintype.card A * 2 ^ Fintype.card B)
      * traceNorm (flipPart (singleBond a b J) (controlled a u) (controlled b v))
        = 1 / 4 * |J| := by
  refine ⟨controlled_unitary hu, controlled_unitary hv, fun p q h => ?_,
    traceNorm_controlled hu hv J⟩
  rw [flipPart_single, Matrix.sum_apply] at h
  obtain ⟨κ, -, hκ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Matrix.smul_apply, kroneckerMap_apply, offDiag_controlled hu, offDiag_controlled hv] at hκ
  have h1 : q.1 = flipOne a p.1 := by
    by_contra hc
    exact hκ (by simp [hc])
  have h2 : q.2 = flipOne b p.2 := by
    by_contra hc
    exact hκ (by simp [hc])
  exact Prod.ext h1 h2

/-- **Theorem 3 (iv), vanishing single-site diagonals.** If `G_{a,a} = G_{b,b} = 0`, the normalized
trace norm is `3 |J| / 8`. -/
theorem theorem_3_iv_zero_gram {UA : Op A} {UB : Op B} (hA : UA ∈ unitaryGroup (Config A) ℂ)
    (hB : UB ∈ unitaryGroup (Config B) ℂ) {a : A} {b : B} (ha : gram UA a a = 0)
    (hb : gram UB b b = 0) (J : ℝ) :
    1 / (2 ^ Fintype.card A * 2 ^ Fintype.card B)
      * traceNorm (flipPart (singleBond a b J) UA UB) = 3 / 8 * |J| :=
  traceNorm_zero_gram hA hB ha hb J

/-- **Theorem 3 (iv), Bell bases.** The Bell bases of two dimers have vanishing single-site
diagonals and the normalized trace norm `3 |J| / 8`. -/
theorem theorem_3_iv_bell (a b : Fin 2) (J : ℝ) :
    bellBasis ∈ unitaryGroup (Config (Fin 2)) ℂ ∧ gram bellBasis a a = 0 ∧
    gram bellBasis b b = 0 ∧
    1 / 16 * traceNorm (flipPart (singleBond a b J) bellBasis bellBasis) = 3 / 8 * |J| := by
  refine ⟨bellBasis_unitary, bell_gram a, bell_gram b, ?_⟩
  have h := traceNorm_zero_gram bellBasis_unitary bellBasis_unitary (bell_gram a) (bell_gram b) J
  have hd : (2 : ℝ) ^ Fintype.card (Fin 2) * 2 ^ Fintype.card (Fin 2) = 16 := by norm_num
  rwa [hd] at h

/-- **Theorem 3 (iv), the Fourier basis.** With the singlet and Fourier basis on one dimer and the
computational basis on the other, the two-cluster part `h` of a single bond with `J ≠ 0` has exactly the
nonzero eigenvalues `±√5/6 |J|`, four times each, and `±√2/6 |J|`, twice each. Its normalized trace
norm is `(2√5 + √2)/24 |J| < |J|/4`. So the infimum over all bases of the two dimers is below
`|J|/4`. -/
theorem theorem_3_iv_fourier (a b : Fin 2) :
    dftBasis ∈ unitaryGroup (Config (Fin 2)) ℂ ∧
    (∀ J : ℝ, 1 / 16 * traceNorm (flipPart (singleBond a b J) dftBasis (1 : Op (Fin 2)))
      = (2 * √5 + √2) / 24 * |J|) ∧
    ∀ J : ℝ, J ≠ 0 →
      (2 * √5 + √2) / 24 * |J| < 1 / 4 * |J| ∧
      (∃ h : (flipPart (singleBond a b J) dftBasis (1 : Op (Fin 2))).IsHermitian,
        (Finset.univ.filter fun i => h.eigenvalues i = √5 / 6 * |J|).card = 4 ∧
        (Finset.univ.filter fun i => h.eigenvalues i = -(√5 / 6 * |J|)).card = 4 ∧
        (Finset.univ.filter fun i => h.eigenvalues i = √2 / 6 * |J|).card = 2 ∧
        (Finset.univ.filter fun i => h.eigenvalues i = -(√2 / 6 * |J|)).card = 2 ∧
        ∀ i, h.eigenvalues i ≠ 0 → h.eigenvalues i = √5 / 6 * |J| ∨
          h.eigenvalues i = -(√5 / 6 * |J|) ∨ h.eigenvalues i = √2 / 6 * |J| ∨
          h.eigenvalues i = -(√2 / 6 * |J|)) ∧
      (⨅ U : unitaryGroup (Config (Fin 2)) ℂ × unitaryGroup (Config (Fin 2)) ℂ,
        1 / 16 * traceNorm (flipPart (singleBond a b J) U.1.1 U.2.1)) < 1 / 4 * |J| := by
  refine ⟨dftBasis_unitary, dft_bond_traceNorm a b, fun J hJ => ⟨dft_value_lt hJ,
    ⟨(dft_bond_moments a b J).1, dft_bond_eigenvalues a b hJ _⟩, ?_⟩⟩
  refine lt_of_le_of_lt (ciInf_le ⟨0, ?_⟩ (⟨dftBasis, dftBasis_unitary⟩, 1)) ?_
  · rintro _ ⟨U, rfl⟩
    exact mul_nonneg (by norm_num) (traceNorm_nonneg _)
  · have h := dft_bond_traceNorm a b J
    exact (le_of_eq h).trans_lt (dft_value_lt hJ)

end SignFloor
