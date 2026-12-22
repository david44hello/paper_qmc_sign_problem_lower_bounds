/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SignFloor.Defs

/-!
# Least eigenvalue and singular values as extreme values
-/

@[expose] public section

open Matrix Module
open scoped ComplexOrder

namespace SignFloor

section Eigenvalue

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem minEigenvalue_le {H : Matrix n n ℂ} (hH : H.IsHermitian) (φ : n → ℂ) :
    minEigenvalue H * ∑ a, ‖φ a‖ ^ 2 ≤ (star φ ⬝ᵥ H *ᵥ φ).re := by
  have hpos : (H - (minEigenvalue H : ℂ) • (1 : Matrix n n ℂ)).PosSemidef := by
    rw [posSemidef_iff_isHermitian_and_spectrum_nonneg]
    refine ⟨hH.sub (by
      ext i j
      by_cases h : i = j <;> simp [h, eq_comm]), ?_⟩
    have h1 : (minEigenvalue H : ℂ) • (1 : Matrix n n ℂ) = algebraMap ℂ _
        (minEigenvalue H : ℂ) := by
      ext i j
      simp [Matrix.algebraMap_matrix_apply, Matrix.one_apply]
    rw [h1, ← spectrum.sub_singleton_eq]
    rintro x ⟨y, hy, z, hz, rfl⟩
    obtain rfl := hz
    rw [hH.spectrum_eq_image_range] at hy
    obtain ⟨_, ⟨i, rfl⟩, rfl⟩ := hy
    exact sub_nonneg.2 (Complex.real_le_real.2
      (csInf_le Matrix.finite_real_spectrum.bddBelow (hH.eigenvalues_mem_spectrum_real i)))
  have h := hpos.re_dotProduct_nonneg φ
  rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul] at h
  have h2 : star φ ⬝ᵥ φ = ((∑ a, ‖φ a‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h2] at h
  simp only [smul_eq_mul, ← Complex.ofReal_mul, map_sub, RCLike.re_to_complex,
    Complex.ofReal_re] at h
  linarith

end Eigenvalue

section SingularValue

variable {m : ℕ}

theorem norm_sq_toEuclideanLin (J : Matrix (Fin m) (Fin m) ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    ‖toEuclideanLin J v‖ ^ 2 = ∑ i : Fin m, singularValue J i ^ 2 *
      ((toEuclideanLin J).isSymmetric_adjoint_comp_self.eigenvectorBasis
        finrank_euclideanSpace_fin).repr v i ^ 2 := by
  set T := toEuclideanLin J
  set b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis finrank_euclideanSpace_fin
  have h1 : ‖T v‖ ^ 2 = inner ℝ v ((LinearMap.adjoint T ∘ₗ T) v) := by
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
  rw [h1, ← b.repr.inner_map_map, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [T.isSymmetric_adjoint_comp_self.eigenvectorBasis_apply_self_apply]
  unfold singularValue
  rw [T.sq_singularValues_fin finrank_euclideanSpace_fin i]
  simp
  ring

theorem norm_sq_repr (J : Matrix (Fin m) (Fin m) ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    ‖v‖ ^ 2 = ∑ i : Fin m, ((toEuclideanLin J).isSymmetric_adjoint_comp_self.eigenvectorBasis
        finrank_euclideanSpace_fin).repr v i ^ 2 := by
  set b := (toEuclideanLin J).isSymmetric_adjoint_comp_self.eigenvectorBasis
    finrank_euclideanSpace_fin
  rw [← b.repr.norm_map, EuclideanSpace.norm_sq_eq]
  simp

/-- The least singular value bounds `‖J v‖` from below. -/
theorem sigmaMin_mul_norm_le (J : Matrix (Fin 3) (Fin 3) ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    sigmaMin J * ‖v‖ ≤ ‖toEuclideanLin J v‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [mul_pow, norm_sq_toEuclideanLin, norm_sq_repr J v, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have h : sigmaMin J ≤ singularValue J i :=
    (toEuclideanLin J).singularValues_antitone (by omega)
  exact pow_le_pow_left₀ ((toEuclideanLin J).singularValues_nonneg 2) h 2

theorem sigmaMin_nonneg (J : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ sigmaMin J :=
  (toEuclideanLin J).singularValues_nonneg 2

end SingularValue

end SignFloor
