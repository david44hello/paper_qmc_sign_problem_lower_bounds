/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SignFloor.Cluster.Fourier

/-!
# The energy of a dimer state and the length of its Bloch vector
-/

@[expose] public section

open Matrix

namespace SignFloor

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The energy `Re ⟨ψ, S₁ · S₂ ψ⟩` of a state of two spins. -/
def dimerEnergy (ψ : Config (Fin 2) → ℂ) : ℝ := (star ψ ⬝ᵥ exchange 0 1 *ᵥ ψ).re

/-- The Euclidean norm of the Bloch vector `⟨ψ, σ₁ ψ⟩` of the first spin. -/
def blochNorm (ψ : Config (Fin 2) → ℂ) : ℝ :=
  √(∑ μ, (star ψ ⬝ᵥ onSite 0 (pauli μ) *ᵥ ψ).re ^ 2)

end

/-- The exchange of two spins in the basis `|00⟩, |01⟩, |10⟩, |11⟩`. -/
theorem exchange_apply (p q r s : Fin 2) : exchange (0 : Fin 2) 1 ![p, q] ![r, s]
    = (if p = s ∧ q = r then 1 / 2 else 0) - (if p = r ∧ q = s then 1 / 4 else 0) := by
  unfold exchange spin
  rw [Matrix.sum_apply]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  simp only [smul_mul_smul_comm, Matrix.smul_apply, onSite_mul_onSite h01]
  have h : ∀ k : Fin 2, k ≠ 0 → k ≠ 1 → (![p, q] : Config (Fin 2)) k = ![r, s] k := by
    intro k h0 h1
    fin_cases k <;> simp at h0 h1
  rw [Fin.sum_univ_three]
  simp only [ite_eq_left h]
  fin_cases p <;> fin_cases q <;> fin_cases r <;> fin_cases s <;> simp [pauli] <;> norm_num

theorem dimerEnergy_eq (ψ : Config (Fin 2) → ℂ) (h : ∑ s, ‖ψ s‖ ^ 2 = 1) :
    dimerEnergy ψ = 1 / 4 - Complex.normSq (ψ ![0, 1] - ψ ![1, 0]) / 2 := by
  simp only [← Complex.normSq_eq_norm_sq, sum_pair] at h
  unfold dimerEnergy
  simp only [dotProduct, mulVec, sum_pair, exchange_apply, Pi.star_apply, RCLike.star_def]
  simp only [Complex.normSq_apply] at h ⊢
  simp
  linarith

theorem star_mulVec_eq_rotated (H : Op (Fin 2)) (ψ : Config (Fin 2) → ℂ) (α : Config (Fin 2)) :
    star ψ ⬝ᵥ H *ᵥ ψ = rotated (Matrix.of fun s _ => ψ s) H α α := by
  rw [rotated_diag]
  simp only [dotProduct, mulVec, Finset.mul_sum, Pi.star_apply, RCLike.star_def, mul_assoc,
    Matrix.of_apply]

theorem blochNorm_sq (ψ : Config (Fin 2) → ℂ) (h : ∑ s, ‖ψ s‖ ^ 2 = 1) : blochNorm ψ ^ 2
    = 1 - 4 * Complex.normSq (ψ ![0, 0] * ψ ![1, 1] - ψ ![0, 1] * ψ ![1, 0]) := by
  unfold blochNorm
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have h1 : ∀ μ, (star ψ ⬝ᵥ onSite 0 (pauli μ) *ᵥ ψ).re
      = bloch (Matrix.of fun s _ => ψ s) 0 ![0, 0] μ := fun μ => by
    rw [star_mulVec_eq_rotated _ _ ![0, 0]]
    rfl
  simp only [h1, bloch_zero, Fin.sum_univ_three, Matrix.of_apply]
  simp only [← Complex.normSq_eq_norm_sq, sum_pair] at h
  generalize ψ ![0, 0] = x at *
  generalize ψ ![0, 1] = y at *
  generalize ψ ![1, 0] = z at *
  generalize ψ ![1, 1] = w at *
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  obtain ⟨z1, z2⟩ := z
  obtain ⟨w1, w2⟩ := w
  simp [Complex.normSq_apply] at h ⊢
  linear_combination (x1 * x1 + x2 * x2 + (y1 * y1 + y2 * y2) + (z1 * z1 + z2 * z2)
    + (w1 * w1 + w2 * w2) + 1) * h

/-- The squared overlap with the singlet is controlled by the concurrence. -/
theorem singlet_overlap_le (x y z w : ℂ)
    (h : ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 + ‖w‖ ^ 2 = 1) :
    ‖y - z‖ ^ 2 ≤ 1 + 2 * ‖x * w - y * z‖ := by
  have h1 : ‖y - z‖ ≤ ‖y‖ + ‖z‖ := norm_sub_le _ _
  have h2 : ‖y * z‖ ≤ ‖x * w - y * z‖ + ‖x * w‖ := by
    have h3 := norm_sub_le (x * w) (x * w - y * z)
    rw [sub_sub_cancel] at h3
    linarith
  rw [norm_mul, norm_mul] at h2
  have h4 : ‖y - z‖ ^ 2 ≤ (‖y‖ + ‖z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖x‖ - ‖w‖)]

/-- **The concurrence--energy inequality.** For a unit vector of two spins with energy
`d = ⟨S₁ · S₂⟩` and length `r` of the Bloch vector of the first spin, `r ≤ 1` and
`d ≥ -1/4 - √(1 - r²) / 2`. So `r² ≤ 1 - (2 d + 1/2)²` if `d ≤ -1/4`, and `d = -3/4` forces
`r = 0`. -/
theorem concurrence_energy (ψ : Config (Fin 2) → ℂ) (h : ∑ s, ‖ψ s‖ ^ 2 = 1) :
    blochNorm ψ ≤ 1 ∧
    -(1 / 4) - 1 / 2 * √(1 - blochNorm ψ ^ 2) ≤ dimerEnergy ψ ∧
    (dimerEnergy ψ ≤ -(1 / 4) → blochNorm ψ ^ 2 ≤ 1 - (2 * dimerEnergy ψ + 1 / 2) ^ 2) ∧
    (dimerEnergy ψ = -(3 / 4) → blochNorm ψ = 0) := by
  have h0 : 0 ≤ blochNorm ψ := Real.sqrt_nonneg _
  have h1 := blochNorm_sq ψ h
  have h2 := dimerEnergy_eq ψ h
  have h3 := singlet_overlap_le (ψ ![0, 0]) (ψ ![0, 1]) (ψ ![1, 0]) (ψ ![1, 1])
    (by rw [← h, sum_pair])
  rw [Complex.normSq_eq_norm_sq] at h1 h2
  set k := ‖ψ ![0, 0] * ψ ![1, 1] - ψ ![0, 1] * ψ ![1, 0]‖
  have hk : 0 ≤ k := norm_nonneg _
  have h4 : 1 - blochNorm ψ ^ 2 = (2 * k) ^ 2 := by
    rw [h1]
    ring
  have h5 : √(1 - blochNorm ψ ^ 2) = 2 * k := by rw [h4, Real.sqrt_sq (by positivity)]
  have key : dimerEnergy ψ ≤ -(1 / 4) → blochNorm ψ ^ 2 ≤ 1 - (2 * dimerEnergy ψ + 1 / 2) ^ 2 := by
    intro hd
    nlinarith
  refine ⟨?_, ?_, key, fun hd => ?_⟩
  · nlinarith [sq_nonneg k]
  · rw [h5, h2]
    linarith
  · have h6 := key (by rw [hd]; norm_num)
    rw [hd] at h6
    nlinarith

end SignFloor
