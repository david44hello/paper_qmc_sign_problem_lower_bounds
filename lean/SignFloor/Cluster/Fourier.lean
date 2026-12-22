/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SignFloor.Cluster.Dimer

/-!
# The singlet and Fourier basis of two spins
-/

@[expose] public section

open Matrix
open scoped Kronecker

namespace SignFloor

theorem omega_conj : (starRingEnd ℂ) omega = omega ^ 2 := by
  rw [omega_sq_eq, omega_eq]
  apply Complex.ext <;> simp

theorem omega_sum : 1 + omega + omega ^ 2 = 0 := by
  rw [omega_sq_eq, omega_eq]
  apply Complex.ext <;> simp
  norm_num

theorem normSq_omega : Complex.normSq omega = 1 := by
  have h : ((Complex.normSq omega : ℝ) : ℂ) = 1 := by
    rw [Complex.normSq_eq_conj_mul_self, omega_conj]
    have := omega_sum
    linear_combination (omega - 1) * this
  exact_mod_cast h

theorem normSq_omega_sq : Complex.normSq (omega ^ 2) = 1 := by
  rw [map_pow, normSq_omega, one_pow]

theorem inv_sqrt_three_sq : ((1 / √3 : ℝ) : ℂ) * ((1 / √3 : ℝ) : ℂ) = 1 / 3 := by
  rw [← Complex.ofReal_mul, div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem inv_sqrt_two_sq : ((1 / √2 : ℝ) : ℂ) * ((1 / √2 : ℝ) : ℂ) = 1 / 2 := by
  rw [← Complex.ofReal_mul, div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- The matrix of the Fourier basis with abbreviations for `1/√3` and `1/√2`. -/
theorem dftMatrix_eq : dftMatrix =
    let c := ((1 / √3 : ℝ) : ℂ)
    let d := ((1 / √2 : ℝ) : ℂ)
    !![0, c, c, c;
       d, c * d, c * (omega * d), c * (omega ^ 2 * d);
       -d, c * d, c * (omega * d), c * (omega ^ 2 * d);
       0, c, c * omega ^ 2, c * (omega ^ 2) ^ 2] := by
  unfold dftMatrix
  ext i j
  fin_cases i <;> fin_cases j <;> simp [div_eq_mul_inv]

theorem dftMatrix_unitary : dftMatrixᴴ * dftMatrix = 1 := by
  have hw := omega_sum
  have hj := omega_conj
  have hc := inv_sqrt_three_sq
  have hd := inv_sqrt_two_sq
  rw [dftMatrix_eq]
  have cc : (starRingEnd ℂ) ((1 / √3 : ℝ) : ℂ) = ((1 / √3 : ℝ) : ℂ) := Complex.conj_ofReal _
  have cd : (starRingEnd ℂ) ((1 / √2 : ℝ) : ℂ) = ((1 / √2 : ℝ) : ℂ) := Complex.conj_ofReal _
  generalize ((1 / √3 : ℝ) : ℂ) = c at *
  generalize ((1 / √2 : ℝ) : ℂ) = d at *
  generalize omega = w at *
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  simp only [conjTranspose_apply, RCLike.star_def]
  fin_cases i <;> fin_cases j <;>
    simp [cc, cd, hj] <;> grind

/-- The state with a given position in the list of basis states. -/
def ofPairIndex : Fin 4 → Config (Fin 2) := ![![0, 0], ![0, 1], ![1, 0], ![1, 1]]

/-- Two-spin states and their positions. -/
def pairEquiv : Config (Fin 2) ≃ Fin 4 where
  toFun := pairIndex
  invFun := ofPairIndex
  left_inv := by decide
  right_inv := by decide

theorem pairOp_unitary {M : Matrix (Fin 4) (Fin 4) ℂ} (hM : Mᴴ * M = 1) :
    pairOp M ∈ unitaryGroup (Config (Fin 2)) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  have h : pairOp M = M.submatrix pairEquiv pairEquiv := rfl
  rw [h, conjTranspose_submatrix, submatrix_mul_equiv, hM, submatrix_one_equiv]

theorem dftBasis_unitary : dftBasis ∈ unitaryGroup (Config (Fin 2)) ℂ :=
  pairOp_unitary dftMatrix_unitary

/-- The Bloch vectors of a triplet Fourier state with phase `ζ`. -/
theorem fourier_bloch (U : Op (Fin 2)) (α : Config (Fin 2)) {ζ : ℂ} (hζ : Complex.normSq ζ = 1)
    (h0 : U ![0, 0] α = ((1 / √3 : ℝ) : ℂ))
    (h1 : U ![0, 1] α = ((1 / √3 : ℝ) : ℂ) * (ζ / (√2 : ℝ)))
    (h2 : U ![1, 0] α = ((1 / √3 : ℝ) : ℂ) * (ζ / (√2 : ℝ)))
    (h3 : U ![1, 1] α = ((1 / √3 : ℝ) : ℂ) * ζ ^ 2) (a : Fin 2) :
    bloch U a α = ![2 * (√2 / 3 * ζ.re), 2 * (√2 / 3 * ζ.im), 0] := by
  have hp := fourier_products hζ
  have hn : Complex.normSq (((1 / √3 : ℝ) : ℂ) * ζ ^ 2) = Complex.normSq ((1 / √3 : ℝ) : ℂ) := by
    rw [map_mul, map_pow, hζ]
    ring
  fin_cases a
  · simp only [Fin.zero_eta]
    rw [bloch_zero, h0, h1, h2, h3, hp, hn, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    congr 3
    ring
  · simp only [Fin.mk_one]
    rw [bloch_one, h0, h1, h2, h3, hp, hn, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    congr 3
    ring

/-- The Bloch vectors of the singlet vanish. -/
theorem singlet_bloch (U : Op (Fin 2)) (α : Config (Fin 2)) (h0 : U ![0, 0] α = 0)
    (h2 : U ![1, 0] α = -U ![0, 1] α) (h3 : U ![1, 1] α = 0) (a : Fin 2) : bloch U a α = 0 := by
  fin_cases a
  · simp only [Fin.zero_eta]
    rw [bloch_zero, h0, h2, h3]
    ext μ
    fin_cases μ <;> simp
  · simp only [Fin.mk_one]
    rw [bloch_one, h0, h2, h3]
    ext μ
    fin_cases μ <;> simp

/-- The Bloch vectors of the Fourier basis, which are the same for both sites. -/
theorem dft_bloch (a : Fin 2) :
    bloch dftBasis a ![0, 0] = 0 ∧
    bloch dftBasis a ![0, 1] = ![2 * (√2 / 3 * 1), 2 * (√2 / 3 * 0), 0] ∧
    bloch dftBasis a ![1, 0] = ![2 * (√2 / 3 * (-1 / 2)), 2 * (√2 / 3 * (√3 / 2)), 0] ∧
    bloch dftBasis a ![1, 1] = ![2 * (√2 / 3 * (-1 / 2)), 2 * (√2 / 3 * -(√3 / 2)), 0] := by
  have e1 := fourier_bloch dftBasis ![0, 1] (ζ := 1) (by simp)
    (by simp [dftBasis, pairOp, pairIndex, dftMatrix])
    (by simp [dftBasis, pairOp, pairIndex, dftMatrix])
    (by simp [dftBasis, pairOp, pairIndex, dftMatrix])
    (by simp [dftBasis, pairOp, pairIndex, dftMatrix]) a
  have e2 := fourier_bloch dftBasis ![1, 0] normSq_omega
    (by simp [dftBasis, pairOp, pairIndex, dftMatrix])
    (by simp [dftBasis, pairOp, pairIndex, dftMatrix])
    (by simp [dftBasis, pairOp, pairIndex, dftMatrix])
    (by simp [dftBasis, pairOp, pairIndex, dftMatrix]) a
  have e3 := fourier_bloch dftBasis ![1, 1] normSq_omega_sq
    (by simp [dftBasis, pairOp, pairIndex, dftMatrix])
    (by simp [dftBasis, pairOp, pairIndex, dftMatrix])
    (by simp [dftBasis, pairOp, pairIndex, dftMatrix])
    (by simp [dftBasis, pairOp, pairIndex, dftMatrix]) a
  refine ⟨singlet_bloch dftBasis ![0, 0] ?_ ?_ ?_ a, e1, ?_, ?_⟩
  · simp [dftBasis, pairOp, pairIndex, dftMatrix]
  · simp [dftBasis, pairOp, pairIndex, dftMatrix]
  · simp [dftBasis, pairOp, pairIndex, dftMatrix]
  · rw [e2, omega_eq]
  · rw [e3, omega_sq_eq]

/-- All blocks of the Gram matrix of the Fourier basis are `diag(1/3, 1/3, 0)`. -/
theorem dft_gram (a a' : Fin 2) : gram dftBasis a a' = diagonal ![1 / 3, 1 / 3, 0] := by
  obtain ⟨h1, h2, h3, h4⟩ := dft_bloch a
  obtain ⟨k1, k2, k3, k4⟩ := dft_bloch a'
  have s2 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have s3 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  ext μ ν
  unfold gram
  simp only [sum_pair, h1, h2, h3, h4, k1, k2, k3, k4, Fintype.card_fin]
  fin_cases μ <;> fin_cases ν <;> simp <;> grind

/-- The Bloch vectors of the computational basis are `(0, 0, ±1)`. -/
theorem one_bloch {B : Type*} [Fintype B] [DecidableEq B] (b : B) (β : Config B) :
    bloch 1 b β = ![0, 0, if β b = 0 then 1 else -1] := by
  funext μ
  unfold bloch rotated
  rw [conjTranspose_one, one_mul, mul_one, onSite_apply, ite_eq_left (fun _ _ => rfl)]
  generalize β b = x
  fin_cases μ <;> fin_cases x <;> simp [pauli]

theorem one_mem_unitary {B : Type*} [Fintype B] [DecidableEq B] :
    (1 : Op B) ∈ unitaryGroup (Config B) ℂ := one_mem _

/-- The Gram traces of the computational basis of two spins. -/
theorem trace_gram_one (b b' : Fin 2) : trace (gram (1 : Op (Fin 2)) b b')
    = if b = b' then 1 else 0 := by
  rw [trace_gram]
  simp only [one_bloch, sum_pair, Fin.sum_univ_three]
  fin_cases b <;> fin_cases b' <;> simp <;> norm_num

end SignFloor
