/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SignFloor.Ceiling

/-!
# Complex conjugation in the computational basis
-/

@[expose] public section

open Matrix

namespace SignFloor

section Matrices

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
theorem conjugate_eq (A : Matrix n n ℂ) : conjugate A = Aᴴᵀ := by
  ext a b
  simp [conjugate, conjTranspose_apply]

omit [DecidableEq n] in
theorem conjugate_rotated (U H : Matrix n n ℂ) :
    conjugate (rotated U H) = rotated (conjugate U) (conjugate H) := by
  unfold rotated
  rw [conjugate_eq, conjugate_eq, conjugate_eq]
  have h : Uᴴᵀᴴ = Uᵀ := by
    ext a b
    simp
  simp only [conjTranspose_mul, transpose_mul, conjTranspose_conjTranspose, mul_assoc, h]

omit [Fintype n] in
theorem comparison_conjugate (H : Matrix n n ℂ) :
    comparison (conjugate H) = conjugate (comparison H) := by
  ext a b
  by_cases h : a = b <;> simp [comparison, conjugate, h]

theorem spectrum_conjugate (H : Matrix n n ℂ) :
    spectrum ℝ (conjugate H) = spectrum ℝ H := by
  ext r
  rw [spectrum.mem_iff, spectrum.mem_iff, not_iff_not, conjugate_eq]
  have h : algebraMap ℝ (Matrix n n ℂ) r - Hᴴᵀ = (algebraMap ℝ (Matrix n n ℂ) r - H)ᴴᵀ := by
    ext a b
    by_cases hab : a = b <;> simp [Matrix.algebraMap_matrix_apply, hab, eq_comm]
  rw [h, isUnit_transpose, isUnit_conjTranspose]

theorem minEigenvalue_conjugate (H : Matrix n n ℂ) :
    minEigenvalue (conjugate H) = minEigenvalue H := by
  unfold minEigenvalue
  rw [spectrum_conjugate]

theorem freeEnergy_conjugate (N : ℕ) (β : ℝ) (H : Matrix n n ℂ) :
    freeEnergy N β (conjugate H) = freeEnergy N β H := by
  unfold freeEnergy
  have h : -(β : ℂ) • conjugate H = (-(β : ℂ) • H)ᴴᵀ := by
    rw [conjugate_eq]
    ext a b
    simp
  rw [h, exp_transpose, exp_conjTranspose, trace_transpose, trace_conjTranspose]
  simp

theorem cost_conjugate (N : ℕ) (β : ℝ) (H U : Matrix n n ℂ) :
    cost N β (conjugate H) (conjugate U) = cost N β H U := by
  unfold cost
  rw [← conjugate_rotated, comparison_conjugate, freeEnergy_conjugate, freeEnergy_conjugate]

theorem groundCost_conjugate (N : ℕ) (H U : Matrix n n ℂ) :
    groundCost N (conjugate H) (conjugate U) = groundCost N H U := by
  unfold groundCost
  rw [← conjugate_rotated, comparison_conjugate, minEigenvalue_conjugate, minEigenvalue_conjugate]

end Matrices

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem conjugate_mem {u : Matrix (Fin 2) (Fin 2) ℂ} (hu : u ∈ specialUnitaryGroup (Fin 2) ℂ) :
    conjugate u ∈ specialUnitaryGroup (Fin 2) ℂ := by
  rw [mem_specialUnitaryGroup_iff] at hu ⊢
  constructor
  · exact map_star_mem_unitaryGroup_iff.2 hu.1
  · rw [conjugate_eq, det_transpose, det_conjTranspose, hu.2, star_one]

/-- Complex conjugation on `SU(2)^V`. -/
def conjugateSites (u : V → specialUnitaryGroup (Fin 2) ℂ) :
    V → specialUnitaryGroup (Fin 2) ℂ := fun i => ⟨conjugate (u i).1, conjugate_mem (u i).2⟩

omit [Fintype V] [DecidableEq V] in
theorem conjugateSites_involutive :
    Function.Involutive (conjugateSites : (V → specialUnitaryGroup (Fin 2) ℂ) → _) := by
  intro u
  funext i
  apply Subtype.ext
  ext a b
  simp [conjugateSites, conjugate]

omit [DecidableEq V] in
theorem siteRotation_conjugateSites (u : V → specialUnitaryGroup (Fin 2) ℂ) :
    siteRotation (conjugateSites u) = conjugate (siteRotation u) := by
  ext s t
  simp [siteRotation, conjugateSites, conjugate, tensor]

theorem optimalCost_conjugate (β : ℝ) (H : Op V) :
    optimalCost β (conjugate H) = optimalCost β H := by
  unfold optimalCost
  rw [← conjugateSites_involutive.surjective.iInf_comp]
  exact iInf_congr fun u => by rw [siteRotation_conjugateSites, cost_conjugate]

theorem optimalGroundCost_conjugate (H : Op V) :
    optimalGroundCost (conjugate H) = optimalGroundCost H := by
  unfold optimalGroundCost
  rw [← conjugateSites_involutive.surjective.iInf_comp]
  exact iInf_congr fun u => by rw [siteRotation_conjugateSites, groundCost_conjugate]

/-- The signs of the Pauli matrices under complex conjugation. -/
def conjugationSign : Fin 3 → ℝ := ![1, -1, 1]

theorem conj_two : (starRingEnd ℂ) 2 = 2 := Complex.ext (by simp) (by simp)

theorem conj_four : (starRingEnd ℂ) 4 = 4 := Complex.ext (by simp) (by simp)

theorem conj_pauli_apply (μ : Fin 3) (a b : Fin 2) :
    (starRingEnd ℂ) (pauli μ a b) = conjugationSign μ * pauli μ a b := by
  fin_cases μ <;> fin_cases a <;> fin_cases b <;> simp [pauli, conjugationSign]

/-- The model with couplings `R J R` and fields `R B`, where `R = diag(1, -1, 1)`. -/
def SpinModel.conjugate (M : SpinModel V) : SpinModel V where
  edges := M.edges
  J e := diagonal conjugationSign * M.J e * diagonal conjugationSign
  B i := diagonal conjugationSign *ᵥ M.B i
  loopless := M.loopless
  simple := M.simple

theorem conjugate_add {m n : Type*} (A B : Matrix m n ℂ) :
    conjugate (A + B) = conjugate A + conjugate B := by
  ext a b
  simp [conjugate]

theorem conjugate_sum {m n ι : Type*} (s : Finset ι) (A : ι → Matrix m n ℂ) :
    conjugate (∑ k ∈ s, A k) = ∑ k ∈ s, conjugate (A k) := by
  ext a b
  simp [conjugate, Matrix.sum_apply]

theorem conjugate_bond {i j : V} (hij : i ≠ j) (J : Matrix (Fin 3) (Fin 3) ℝ) :
    conjugate (bond i j J)
      = bond i j (diagonal conjugationSign * J * diagonal conjugationSign) := by
  ext s t
  unfold conjugate
  rw [map_apply, bond_apply hij, bond_apply hij]
  split_ifs
  · simp only [map_mul, map_sum, conj_pauli_apply, mul_diagonal, diagonal_mul,
      Complex.conj_ofReal]
    congr 1
    · simp [conj_four]
    · refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
      push_cast
      ring
  · simp

theorem conjugate_zeeman (B : V → Fin 3 → ℝ) :
    conjugate (zeeman B) = zeeman fun i => diagonal conjugationSign *ᵥ B i := by
  ext s t
  unfold conjugate zeeman spin
  simp only [map_apply, Matrix.sum_apply, Matrix.smul_apply, onSite_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun μ _ => ?_
  simp only [mulVec_diagonal]
  split_ifs
  · simp only [smul_eq_mul, map_mul, conj_pauli_apply, Complex.conj_ofReal]
    push_cast
    simp only [map_div₀, map_one, conj_two]
    ring
  · simp

theorem conjugate_hamiltonian (M : SpinModel V) :
    conjugate M.hamiltonian = M.conjugate.hamiltonian := by
  unfold SpinModel.hamiltonian
  rw [conjugate_add, conjugate_sum, conjugate_zeeman]
  congr 1
  exact Finset.sum_congr rfl fun e he => conjugate_bond (M.loopless e he) _

end SignFloor
