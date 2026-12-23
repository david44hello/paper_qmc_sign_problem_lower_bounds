/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SignFloor.Tensor

/-!
# Single-site rotations act on couplings and fields by rotations of `ℝ³`
-/

@[expose] public section

open Matrix

namespace SignFloor

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem adjointRotation_eq {u : Matrix (Fin 2) (Fin 2) ℂ} {a1 a2 b1 b2 : ℝ}
    (hu : u = !![(⟨a1, a2⟩ : ℂ), ⟨-b1, b2⟩; ⟨b1, b2⟩, ⟨a1, -a2⟩]) :
    adjointRotation u =
      !![a1 ^ 2 - a2 ^ 2 - b1 ^ 2 + b2 ^ 2, 2 * (a1 * a2 - b1 * b2), 2 * (a1 * b1 + a2 * b2);
         -2 * (a1 * a2 + b1 * b2), a1 ^ 2 - a2 ^ 2 + b1 ^ 2 - b2 ^ 2, 2 * (a1 * b2 - a2 * b1);
         2 * (a2 * b2 - a1 * b1), -2 * (a2 * b1 + a1 * b2),
           a1 ^ 2 + a2 ^ 2 - b1 ^ 2 - b2 ^ 2] := by
  unfold adjointRotation
  rw [hu]
  ext μ α
  fin_cases μ <;> fin_cases α <;>
    simp [pauli, Matrix.mul_apply, Fin.sum_univ_two, trace_fin_two] <;> ring

theorem adjointRotation_mem (u : specialUnitaryGroup (Fin 2) ℂ) :
    adjointRotation u.1 ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  obtain ⟨a1, a2, b1, b2, h, hu⟩ := su2_form u
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff, adjointRotation_eq hu]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
      first
        | linear_combination (a1 ^ 2 + a2 ^ 2 + b1 ^ 2 + b2 ^ 2 + 1) * h
        | ring
  · rw [det_fin_three]
    simp
    linear_combination ((a1 ^ 2 + a2 ^ 2 + b1 ^ 2 + b2 ^ 2) ^ 2
      + (a1 ^ 2 + a2 ^ 2 + b1 ^ 2 + b2 ^ 2) + 1) * h

section Linear

variable {n : Type*} [Fintype n]

theorem rotated_add (U A B : Matrix n n ℂ) : rotated U (A + B) = rotated U A + rotated U B := by
  simp only [rotated, Matrix.mul_add, Matrix.add_mul]

theorem rotated_smul (U : Matrix n n ℂ) (c : ℂ) (A : Matrix n n ℂ) :
    rotated U (c • A) = c • rotated U A := by
  simp only [rotated, Matrix.mul_smul, Matrix.smul_mul]

theorem rotated_sum {ι : Type*} (U : Matrix n n ℂ) (s : Finset ι) (A : ι → Matrix n n ℂ) :
    rotated U (∑ k ∈ s, A k) = ∑ k ∈ s, rotated U (A k) := by
  simp only [rotated, Matrix.mul_sum, Matrix.sum_mul]

theorem rotated_mul [DecidableEq n] {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ)
    (A B : Matrix n n ℂ) : rotated U (A * B) = rotated U A * rotated U B := by
  have h : U * Uᴴ = 1 := mem_unitaryGroup_iff.1 hU
  unfold rotated
  calc Uᴴ * (A * B) * U = Uᴴ * A * 1 * B * U := by simp only [mul_one, mul_assoc]
    _ = _ := by rw [← h]; simp only [mul_assoc]

end Linear

theorem rotated_spin (u : V → specialUnitaryGroup (Fin 2) ℂ) (i : V) (μ : Fin 3) :
    rotated (siteRotation u) (spin i μ)
      = ∑ α, (adjointRotation (u i).1 μ α : ℂ) • spin i α := by
  unfold spin
  rw [rotated_smul, rotated_onSite, conj_pauli]
  change (1 / 2 : ℂ) • onSiteLin i _ = _
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_smul, smul_comm]
  rfl

theorem rotated_bond (u : V → specialUnitaryGroup (Fin 2) ℂ) (i j : V)
    (J : Matrix (Fin 3) (Fin 3) ℝ) :
    rotated (siteRotation u) (bond i j J)
      = bond i j ((adjointRotation (u i).1)ᵀ * J * adjointRotation (u j).1) := by
  unfold bond
  simp only [rotated_sum, rotated_smul, rotated_mul (siteRotation_unitary u), rotated_spin]
  simp only [Fin.sum_univ_three, Matrix.mul_apply, transpose_apply, Complex.ofReal_add,
    Complex.ofReal_mul]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, add_smul]
  module

theorem rotated_zeeman (u : V → specialUnitaryGroup (Fin 2) ℂ) (B : V → Fin 3 → ℝ) :
    rotated (siteRotation u) (zeeman B)
      = zeeman fun i => (adjointRotation (u i).1)ᵀ *ᵥ B i := by
  unfold zeeman
  rw [rotated_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [rotated_sum, rotated_smul, rotated_spin]
  simp only [Fin.sum_univ_three, mulVec, dotProduct, transpose_apply, Complex.ofReal_add,
    Complex.ofReal_mul]
  module

/-- The spin model seen from the rotated frame. -/
noncomputable def SpinModel.rotate (M : SpinModel V) (u : V → specialUnitaryGroup (Fin 2) ℂ) :
    SpinModel V where
  edges := M.edges
  J e := (adjointRotation (u e.1).1)ᵀ * M.J e * adjointRotation (u e.2).1
  B i := (adjointRotation (u i).1)ᵀ *ᵥ M.B i
  loopless := M.loopless
  simple := M.simple

/-- A single-site rotation of the Hamiltonian is the Hamiltonian with rotated couplings `O_iᵀ J O_j`
and rotated fields `O_iᵀ B_i`. -/
theorem rotated_hamiltonian (M : SpinModel V) (u : V → specialUnitaryGroup (Fin 2) ℂ) :
    rotated (siteRotation u) M.hamiltonian = (M.rotate u).hamiltonian := by
  unfold SpinModel.hamiltonian
  rw [rotated_add, rotated_sum, rotated_zeeman]
  congr 1
  exact Finset.sum_congr rfl fun e _ => rotated_bond u e.1 e.2 (M.J e)

end SignFloor
