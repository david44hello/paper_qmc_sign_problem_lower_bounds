/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SignFloor.Cluster.Bases
public import SignFloor.Cluster.TwoDimers

/-!
# Theorem 3, part (v): concurrence, bases of a dimer and the orthogonal-dimer escape
-/

@[expose] public section

open Matrix

namespace SignFloor

/-- **Theorem 3 (v), the concurrence--energy inequality**, with `√(1 - r²)` in the place of the
concurrence, which is not defined here. For a unit vector `ψ` of two spins let
`d = ⟨ψ, S₁ · S₂ ψ⟩` and let `r` be the length of the Bloch vector `⟨ψ, σ₁ ψ⟩`. Then `r ≤ 1` and
`d ≥ -1/4 - √(1 - r²)/2`. So `r² ≤ 1 - (2d + 1/2)²` for `d ≤ -1/4`, which tends to zero for
`d → -3/4`, and `d = -3/4` forces `r = 0`. -/
theorem theorem_3_v_concurrence (ψ : Config (Fin 2) → ℂ) (hψ : ∑ s, ‖ψ s‖ ^ 2 = 1) :
    let d := (star ψ ⬝ᵥ (∑ μ, spin 0 μ * spin 1 μ) *ᵥ ψ).re
    let r := √(∑ μ, (star ψ ⬝ᵥ onSite 0 (pauli μ) *ᵥ ψ).re ^ 2)
    r ≤ 1 ∧ -(1 / 4) - 1 / 2 * √(1 - r ^ 2) ≤ d ∧
    (d ≤ -(1 / 4) → r ^ 2 ≤ 1 - (2 * d + 1 / 2) ^ 2) ∧ (d = -(3 / 4) → r = 0) :=
  concurrence_energy ψ hψ

/-- **Theorem 3 (v), bases of a dimer.** All Bloch vectors of the Bell basis vanish, so
`G_{a,a} = 0`, and a single bond has the weight `3/16 J²`. The singlet-triplet basis contains the
product states `|00⟩` and `|11⟩`, has `G_{a,a} = diag(0, 0, 1/2)` and the weight `9/64 J²` if used
on both dimers. With the computational basis on `B`, the change from the computational basis to the
Fourier basis on `A` lowers the least diagonal entry of `S₁ · S₂` from `-1/4` to `-3/4` and reduces
the weight from `1/8 J²` to `1/12 J²`. -/
theorem theorem_3_v_bases :
    (bellBasis ∈ unitaryGroup (Config (Fin 2)) ℂ ∧ (∀ a α, bloch bellBasis a α = 0) ∧
      (∀ a, gram bellBasis a a = 0) ∧ ∀ (a b : Fin 2) (J : ℝ),
        1 / 16 * frobeniusSq (flipPart (singleBond a b J) bellBasis bellBasis) = 3 / 16 * J ^ 2) ∧
    (stBasis ∈ unitaryGroup (Config (Fin 2)) ℂ ∧
      stBasis *ᵥ Pi.single ![0, 1] 1 = Pi.single ![0, 0] 1 ∧
      stBasis *ᵥ Pi.single ![1, 1] 1 = Pi.single ![1, 1] 1 ∧
      (∀ a, gram stBasis a a = diagonal ![0, 0, 1 / 2]) ∧ ∀ (a b : Fin 2) (J : ℝ),
        1 / 16 * frobeniusSq (flipPart (singleBond a b J) stBasis stBasis) = 9 / 64 * J ^ 2) ∧
    (∀ (a b : Fin 2) (J : ℝ),
      1 / 16 * frobeniusSq (flipPart (singleBond a b J) 1 1) = 1 / 8 * J ^ 2 ∧
      1 / 16 * frobeniusSq (flipPart (singleBond a b J) dftBasis 1) = 1 / 12 * J ^ 2) ∧
    IsLeast (Set.range fun α => (rotated (1 : Op (Fin 2)) (∑ μ, spin 0 μ * spin 1 μ) α α).re)
      (-(1 / 4)) ∧
    IsLeast (Set.range fun α => (rotated dftBasis (∑ μ, spin 0 μ * spin 1 μ) α α).re)
      (-(3 / 4)) := by
  have hcol : ∀ α β : Config (Fin 2), (∀ s, stBasis s α = if s = β then 1 else 0) →
      stBasis *ᵥ Pi.single α 1 = Pi.single β 1 := by
    intro α β h
    rw [mulVec_single_one]
    funext s
    rw [Pi.single_apply]
    exact h s
  refine ⟨⟨bellBasis_unitary, bell_bloch, bell_gram, fun a b J => (weight_values a b J).1⟩,
    ⟨stBasis_unitary, hcol _ _ fun s => ?_, hcol _ _ fun s => ?_, st_gram,
      fun a b J => (weight_values a b J).2.1⟩,
    fun a b J => (weight_values a b J).2.2, least_diagonal.1, least_diagonal.2⟩
  · rcases config_pair_cases s with rfl | rfl | rfl | rfl <;>
      simp [stBasis, pairOp, pairIndex, stMatrix]
  · rcases config_pair_cases s with rfl | rfl | rfl | rfl <;>
      simp [stBasis, pairOp, pairIndex, stMatrix]

/-- **Theorem 3 (v), orthogonal dimers.** Let `H = J_d ∑_m S_{m,1} · S_{m,2} + ∑_k J'_k (S_{A k,1} +
S_{A k,2}) · S_{B k}`, where the site `B k` is not on the dimer `A k`. The total spin of a dimer
annihilates the product `S` of singlets. So `S` is an eigenvector of `H`, and its coordinate vector
in the product of the singlet-triplet bases, a basis vector, is an eigenvector of the comparison
matrix, both with the energy `-3/8 J_d` per site. The comparison cost of these bases at temperature
zero vanishes if this is the ground energy of both matrices, and it is positive if this is the
ground energy of `H` and the comparison matrix has a lower one. -/
theorem theorem_3_v_dimers {D K : Type*} [Fintype D] [DecidableEq D] [Nonempty D] [Fintype K]
    (Jd : ℝ) (J' : K → ℝ) (A : K → D) (B : K → D × Fin 2) (hB : ∀ k, (B k).1 ≠ A k) :
    let H := dimerHamiltonian Jd J' A B
    let U := stTotal D
    let S := singletProduct D
    let N := Fintype.card (D × Fin 2)
    H.IsHermitian ∧ U ∈ unitaryGroup (Config (D × Fin 2)) ℂ ∧
    ∑ s, ‖S s‖ ^ 2 = 1 ∧ (∀ m μ, dimerSpin m μ *ᵥ S = 0) ∧
    H *ᵥ S = ((-(3 / 8) * Jd * N : ℝ) : ℂ) • S ∧
    Uᴴ *ᵥ S = Pi.single (zeroConfig D) 1 ∧
    comparison (rotated U H) *ᵥ (Uᴴ *ᵥ S) = ((-(3 / 8) * Jd * N : ℝ) : ℂ) • (Uᴴ *ᵥ S) ∧
    (minEigenvalue H = -(3 / 8) * Jd * N →
      minEigenvalue (comparison (rotated U H)) = -(3 / 8) * Jd * N → groundCost N H U = 0) ∧
    (minEigenvalue H = -(3 / 8) * Jd * N →
      minEigenvalue (comparison (rotated U H)) / N < -(3 / 8) * Jd → 0 < groundCost N H U) := by
  intro H U S N
  have hU : U ∈ unitaryGroup (Config (D × Fin 2)) ℂ := stTotal_unitary
  have hN : (N : ℝ) = 2 * Fintype.card D := by
    simp only [N, Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 Fintype.card_pos
  have hE : -(3 / 4) * Jd * Fintype.card D = -(3 / 8) * Jd * N := by
    rw [hN]
    ring
  have h1 : H *ᵥ S = ((-(3 / 8) * Jd * N : ℝ) : ℂ) • S := by
    rw [← hE]
    exact dimerHamiltonian_singletProduct Jd J' A B hB
  have hS : S = U *ᵥ Pi.single (zeroConfig D) 1 := singletProduct_eq_mulVec
  have h2 : Uᴴ *ᵥ S = Pi.single (zeroConfig D) 1 := by
    rw [hS, mulVec_mulVec, show Uᴴ * U = 1 from mem_unitaryGroup_iff'.1 hU, one_mulVec]
  refine ⟨dimerHamiltonian_isHermitian Jd J' A B hB, hU, ?_, dimerSpin_singletProduct, h1, h2,
    ?_, fun e1 e2 => ?_, fun e1 e2 => ?_⟩
  · rw [hS, unitary_norm hU, Finset.sum_eq_single (zeroConfig D) (fun t _ h => by simp [h])
      (by simp)]
    simp
  · rw [h2]
    rw [hS] at h1
    exact (comparison_basis_eigenvector hU h1).2
  · unfold groundCost
    rw [e1, e2, sub_self]
  · unfold groundCost
    rw [e1, mul_div_assoc, div_self hN0.ne', mul_one]
    linarith

/-- **Theorem 3 (v), two dimers.** For `H = J_d (S₁ · S₂ + S₃ · S₄) + J' (S₁ + S₂) · (S₃ + S₄)` with
`J' ≥ 0` a diagonal matrix of signs turns `U† H U` in the singlet-triplet bases into its comparison
matrix. So both ground energies are equal and the comparison cost at temperature zero vanishes. For
`J' > J_d` the ground energy is below the energy `-3/2 J_d` of the product of singlets. -/
theorem theorem_3_v_two_dimers (Jd J' : ℝ) :
    let H : Op (Fin 2 × Fin 2) :=
      (Jd : ℂ) • (∑ μ, spin (0, 0) μ * spin (0, 1) μ + ∑ μ, spin (1, 0) μ * spin (1, 1) μ)
        + (J' : ℂ) • ∑ μ, (spin (0, 0) μ + spin (0, 1) μ) * (spin (1, 0) μ + spin (1, 1) μ)
    let U := stTotal (Fin 2)
    H *ᵥ singletProduct (Fin 2) = ((-(3 / 2) * Jd : ℝ) : ℂ) • singletProduct (Fin 2) ∧
    (0 ≤ J' → (∃ ε : Config (Fin 2 × Fin 2) → ℝ, (∀ s, ε s = 1 ∨ ε s = -1) ∧
        comparison (rotated U H)
          = diagonal (fun s => (ε s : ℂ)) * rotated U H * diagonal fun s => (ε s : ℂ)) ∧
      minEigenvalue (comparison (rotated U H)) = minEigenvalue H ∧ groundCost 4 H U = 0) ∧
    (Jd < J' → minEigenvalue H < -(3 / 2) * Jd) := by
  intro H U
  have hH : H = twoDimers Jd J' := rfl
  have hmin : 0 ≤ J' → minEigenvalue (comparison (rotated U H)) = minEigenvalue H := by
    intro hJ
    have h1 : diagonal (fun s => (pairSign s : ℂ)) * rotated U H * diagonal (fun s =>
        (pairSign s : ℂ)) = rotated (diagonal fun s => (pairSign s : ℂ)) (rotated U H) := by
      unfold rotated
      rw [diagonal_conjTranspose]
      congr 3
      funext s
      rw [Pi.star_apply, RCLike.star_def, Complex.conj_ofReal]
    rw [hH, twoDimers_comparison Jd hJ, ← hH, h1, minEigenvalue_rotated pairSign_unitary,
      minEigenvalue_rotated stTotal_unitary]
  refine ⟨?_, fun hJ => ⟨⟨pairSign, fun s => mul_self_eq_one_iff.1 (stSign_sq _), ?_⟩, hmin hJ, ?_⟩,
    fun h1 => ?_⟩
  · rw [hH, twoDimers_eq, dimerHamiltonian_singletProduct _ _ _ _ fun _ => by simp]
    congr 2
    rw [Fintype.card_fin]
    push_cast
    ring
  · rw [hH]
    exact twoDimers_comparison Jd hJ
  · unfold groundCost
    rw [hmin hJ, sub_self]
  · rw [hH]
    refine (twoDimers_energy_le Jd J').trans_lt ?_
    linarith

end SignFloor
