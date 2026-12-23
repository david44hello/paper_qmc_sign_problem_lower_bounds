/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SignFloor.Paper.Theorem3
public import SignFloor.Cluster.Schatten
public import SignFloor.Cluster.Concurrence

/-!
# The Bell basis and the singlet-triplet basis of two spins
-/

@[expose] public section

open Matrix
open scoped Kronecker

namespace SignFloor

noncomputable section

/-- The Bell basis: the columns are the singlet `(|01⟩ - |10⟩)/√2`, `Φ± = (|00⟩ ± |11⟩)/√2` and
`Ψ⁺ = (|01⟩ + |10⟩)/√2`. -/
def bellMatrix : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 1 / √2, 1 / √2, 0;
     1 / √2, 0, 0, 1 / √2;
     -(1 / √2), 0, 0, 1 / √2;
     0, 1 / √2, -(1 / √2), 0]

/-- The Bell basis of two spins. -/
def bellBasis : Op (Fin 2) := pairOp bellMatrix

end

theorem inv_sqrt_two_cast : ((√2 : ℝ) : ℂ)⁻¹ = ((1 / √2 : ℝ) : ℂ) := by
  push_cast
  rw [one_div]

theorem inv_sqrt_two_mul : ((√2 : ℝ) : ℂ)⁻¹ * ((√2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
  rw [inv_sqrt_two_cast, inv_sqrt_two_sq]

theorem inv_sqrt_two_conj : (starRingEnd ℂ) (((√2 : ℝ) : ℂ)⁻¹) = ((√2 : ℝ) : ℂ)⁻¹ := by
  rw [map_inv₀, Complex.conj_ofReal]

theorem bellMatrix_unitary : bellMatrixᴴ * bellMatrix = 1 := by
  have h2 := inv_sqrt_two_mul
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  simp only [conjTranspose_apply, RCLike.star_def, bellMatrix]
  fin_cases i <;> fin_cases j <;> simp [h2] <;> norm_num

theorem stMatrix_unitary : stMatrixᴴ * stMatrix = 1 := by
  have h2 := inv_sqrt_two_mul
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  simp only [conjTranspose_apply, RCLike.star_def, stMatrix]
  fin_cases i <;> fin_cases j <;> simp [h2] <;> norm_num

theorem bellBasis_unitary : bellBasis ∈ unitaryGroup (Config (Fin 2)) ℂ :=
  pairOp_unitary bellMatrix_unitary

theorem stBasis_unitary : stBasis ∈ unitaryGroup (Config (Fin 2)) ℂ :=
  pairOp_unitary stMatrix_unitary

theorem config_pair_cases (α : Config (Fin 2)) :
    α = ![0, 0] ∨ α = ![0, 1] ∨ α = ![1, 0] ∨ α = ![1, 1] := by
  revert α
  decide

theorem bell_bloch (a : Fin 2) (α : Config (Fin 2)) : bloch bellBasis a α = 0 := by
  rcases config_pair_cases α with rfl | rfl | rfl | rfl <;> fin_cases a <;>
    simp only [Fin.zero_eta, Fin.mk_one, bloch_zero, bloch_one] <;> ext μ <;> fin_cases μ <;>
    simp [bellBasis, pairOp, pairIndex, bellMatrix]

theorem bell_gram (a : Fin 2) : gram bellBasis a a = 0 := by
  ext μ ν
  unfold gram
  simp [bell_bloch]

/-- The Bloch vectors of the singlet-triplet basis. -/
theorem st_bloch (a : Fin 2) :
    bloch stBasis a ![0, 0] = 0 ∧ bloch stBasis a ![0, 1] = ![0, 0, 1] ∧
    bloch stBasis a ![1, 0] = 0 ∧ bloch stBasis a ![1, 1] = ![0, 0, -1] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> fin_cases a <;>
    simp only [Fin.zero_eta, Fin.mk_one, bloch_zero, bloch_one] <;> ext μ <;> fin_cases μ <;>
    simp [stBasis, pairOp, pairIndex, stMatrix]

theorem st_gram (a : Fin 2) : gram stBasis a a = diagonal ![0, 0, 1 / 2] := by
  obtain ⟨h1, h2, h3, h4⟩ := st_bloch a
  ext μ ν
  unfold gram
  simp only [sum_pair, h1, h2, h3, h4, Fintype.card_fin]
  fin_cases μ <;> fin_cases ν <;> simp; norm_num

theorem one_gram (b : Fin 2) : gram (1 : Op (Fin 2)) b b = diagonal ![0, 0, 1] := by
  ext μ ν
  unfold gram
  simp only [sum_pair, one_bloch, Fintype.card_fin]
  fin_cases b <;> fin_cases μ <;> fin_cases ν <;> simp <;> norm_num

/-- The Frobenius weight of a single bond in terms of the two diagonal Gram blocks. -/
theorem weight_single {UA UB : Op (Fin 2)} (hA : UA ∈ unitaryGroup (Config (Fin 2)) ℂ)
    (hB : UB ∈ unitaryGroup (Config (Fin 2)) ℂ) (a b : Fin 2) (J : ℝ) :
    1 / 16 * frobeniusSq (flipPart (singleBond a b J) UA UB)
      = 1 / 16 * J ^ 2 * trace ((1 - gram UA a a) * (1 - gram UB b b)ᵀ) := by
  have h := frobeniusSq_flipPart (singleBond a b J) hA hB
  have hd : (2 : ℝ) ^ Fintype.card (Fin 2) * 2 ^ Fintype.card (Fin 2) = 16 := by norm_num
  rw [hd] at h
  rw [h, Finset.sum_eq_single a (fun a' _ h => by simp [singleBond, h]) (by simp),
    Finset.sum_eq_single a (fun a' _ h => by simp [singleBond, h]) (by simp),
    Finset.sum_eq_single b (fun a' _ h => by simp [singleBond, h]) (by simp),
    Finset.sum_eq_single b (fun a' _ h => by simp [singleBond, h]) (by simp)]
  simp only [singleBond, and_self, ite_true]
  ring

/-- The single-bond weights of the bases of two dimers. -/
theorem weight_values (a b : Fin 2) (J : ℝ) :
    1 / 16 * frobeniusSq (flipPart (singleBond a b J) bellBasis bellBasis) = 3 / 16 * J ^ 2 ∧
    1 / 16 * frobeniusSq (flipPart (singleBond a b J) stBasis stBasis) = 9 / 64 * J ^ 2 ∧
    1 / 16 * frobeniusSq (flipPart (singleBond a b J) 1 1) = 1 / 8 * J ^ 2 ∧
    1 / 16 * frobeniusSq (flipPart (singleBond a b J) dftBasis 1) = 1 / 12 * J ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [weight_single bellBasis_unitary bellBasis_unitary, bell_gram, bell_gram]
    simp
    ring
  · rw [weight_single stBasis_unitary stBasis_unitary, st_gram, st_gram]
    simp [trace, Fin.sum_univ_three, Matrix.mul_apply, Matrix.one_apply, diagonal_apply]
    ring
  · rw [weight_single one_mem_unitary one_mem_unitary, one_gram, one_gram]
    simp [trace, Fin.sum_univ_three, Matrix.mul_apply, Matrix.one_apply, diagonal_apply]
    ring
  · rw [weight_single dftBasis_unitary one_mem_unitary, one_gram, dft_gram]
    simp [trace, Fin.sum_univ_three, Matrix.mul_apply, Matrix.one_apply, diagonal_apply]
    ring

/-- The diagonal entries of `S₁ · S₂` in a rotated basis. -/
theorem rotated_exchange_diag {U : Op (Fin 2)} (hU : U ∈ unitaryGroup (Config (Fin 2)) ℂ)
    (α : Config (Fin 2)) : (rotated U (exchange 0 1) α α).re
      = 1 / 4 - Complex.normSq (U ![0, 1] α - U ![1, 0] α) / 2 := by
  have h1 : ∑ s, ‖U s α‖ ^ 2 = 1 := by
    have h := congrFun (congrFun (mem_unitaryGroup_iff'.1 hU) α) α
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    simp only [star_apply, RCLike.star_def, ← Complex.normSq_eq_conj_mul_self] at h
    simp only [← Complex.normSq_eq_norm_sq]
    exact_mod_cast h
  rw [← dimerEnergy_eq (fun s => U s α) h1]
  unfold dimerEnergy
  rw [star_mulVec_eq_rotated _ _ α, rotated_diag, rotated_diag]
  rfl

/-- The least diagonal entry of `S₁ · S₂` is `-1/4` in the computational basis and `-3/4` in the
singlet and Fourier basis. -/
theorem least_diagonal :
    IsLeast (Set.range fun α => (rotated (1 : Op (Fin 2)) (exchange 0 1) α α).re) (-(1 / 4)) ∧
    IsLeast (Set.range fun α => (rotated dftBasis (exchange 0 1) α α).re) (-(3 / 4)) := by
  have h2 : Complex.normSq (((√2 : ℝ) : ℂ)⁻¹ + ((√2 : ℝ) : ℂ)⁻¹) = 2 := by
    rw [← two_mul, map_mul, map_inv₀, Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num),
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.normSq_ofReal]
    norm_num
  have n1 : (![0, 1] : Config (Fin 2)) ≠ ![1, 0] := by decide
  have n2 : (![0, 1] : Config (Fin 2)) ≠ ![0, 0] := by decide
  have n3 : (![0, 1] : Config (Fin 2)) ≠ ![1, 1] := by decide
  have n4 : (![1, 0] : Config (Fin 2)) ≠ ![0, 0] := by decide
  have n5 : (![1, 0] : Config (Fin 2)) ≠ ![1, 1] := by decide
  refine ⟨⟨⟨![0, 1], ?_⟩, ?_⟩, ⟨⟨![0, 0], ?_⟩, ?_⟩⟩
  · beta_reduce
    rw [rotated_exchange_diag one_mem_unitary]
    simp [n1.symm]
    norm_num
  · rintro _ ⟨α, rfl⟩
    beta_reduce
    rw [rotated_exchange_diag one_mem_unitary]
    rcases config_pair_cases α with rfl | rfl | rfl | rfl <;>
      simp [n1, n1.symm, n2, n3, n4, n5] <;> norm_num
  · beta_reduce
    rw [rotated_exchange_diag dftBasis_unitary]
    simp [dftBasis, pairOp, pairIndex, dftMatrix, h2]
    norm_num
  · rintro _ ⟨α, rfl⟩
    beta_reduce
    rw [rotated_exchange_diag dftBasis_unitary]
    rcases config_pair_cases α with rfl | rfl | rfl | rfl <;>
      simp [dftBasis, pairOp, pairIndex, dftMatrix, h2] <;> norm_num

end SignFloor
