/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SignFloor.TwoFlip

/-!
# Singular values of small real matrices
-/

@[expose] public section

open Matrix Module

namespace SignFloor

section General

variable {m : ℕ}

/-- An orthonormal basis of right singular vectors. -/
noncomputable def rightBasis (A : Matrix (Fin m) (Fin m) ℝ) :
    OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)) :=
  (toEuclideanLin A).isSymmetric_adjoint_comp_self.eigenvectorBasis finrank_euclideanSpace_fin

theorem norm_sq_apply (A : Matrix (Fin m) (Fin m) ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    ‖toEuclideanLin A v‖ ^ 2 = ∑ i : Fin m, singularValue A i ^ 2 * (rightBasis A).repr v i ^ 2 :=
  norm_sq_toEuclideanLin A v

theorem norm_sq_eq_repr (A : Matrix (Fin m) (Fin m) ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    ‖v‖ ^ 2 = ∑ i : Fin m, (rightBasis A).repr v i ^ 2 :=
  norm_sq_repr A v

theorem singularValue_nonneg (A : Matrix (Fin m) (Fin m) ℝ) (k : ℕ) : 0 ≤ singularValue A k :=
  (toEuclideanLin A).singularValues_nonneg k

theorem singularValue_antitone (A : Matrix (Fin m) (Fin m) ℝ) : Antitone (singularValue A) :=
  (toEuclideanLin A).singularValues_antitone

theorem inner_rightBasis (A : Matrix (Fin m) (Fin m) ℝ) (k l : Fin m) :
    inner ℝ (toEuclideanLin A (rightBasis A k)) (toEuclideanLin A (rightBasis A l))
      = if k = l then singularValue A k ^ 2 else 0 := by
  have h := (toEuclideanLin A).isSymmetric_adjoint_comp_self.apply_eigenvectorBasis
    finrank_euclideanSpace_fin l
  rw [← LinearMap.adjoint_inner_right, ← LinearMap.comp_apply]
  change inner ℝ (rightBasis A k) (((LinearMap.adjoint (toEuclideanLin A)) ∘ₗ
    (toEuclideanLin A)) (rightBasis A l)) = _
  unfold rightBasis at *
  rw [h, inner_smul_right, OrthonormalBasis.inner_eq_ite]
  unfold singularValue
  split_ifs with hkl
  · subst hkl
    rw [(toEuclideanLin A).sq_singularValues_fin finrank_euclideanSpace_fin k]
    simp
  · simp

theorem norm_rightBasis (A : Matrix (Fin m) (Fin m) ℝ) (k : Fin m) :
    ‖toEuclideanLin A (rightBasis A k)‖ = singularValue A k := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (singularValue_nonneg A k), ← real_inner_self_eq_norm_sq,
    inner_rightBasis, ite_eq_left rfl]

theorem singularValue_first {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {c : ℝ}
    (h : ∀ v, ‖toEuclideanLin A v‖ ≤ c * ‖v‖) {v : EuclideanSpace ℝ (Fin (m + 1))}
    (hv : ‖v‖ = 1) (hc : ‖toEuclideanLin A v‖ = c) : singularValue A 0 = c := by
  have hc0 : 0 ≤ c := hc ▸ norm_nonneg _
  apply le_antisymm
  · have h1 := h (rightBasis A 0)
    rwa [norm_rightBasis, (rightBasis A).norm_eq_one, mul_one] at h1
  · refine le_of_sq_le_sq ?_ (singularValue_nonneg A 0)
    have h1 : singularValue A 0 ^ 2 = singularValue A 0 ^ 2 * ‖v‖ ^ 2 := by
      rw [hv, one_pow, mul_one]
    rw [← hc, norm_sq_apply, h1, norm_sq_eq_repr A v, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact pow_le_pow_left₀ (singularValue_nonneg A _) (singularValue_antitone A (Nat.zero_le _)) 2

theorem singularValue_last {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {c : ℝ}
    (h : ∀ v, c * ‖v‖ ≤ ‖toEuclideanLin A v‖) {v : EuclideanSpace ℝ (Fin (m + 1))}
    (hv : ‖v‖ = 1) (hc : ‖toEuclideanLin A v‖ = c) : singularValue A m = c := by
  have hc0 : 0 ≤ c := hc ▸ norm_nonneg _
  apply le_antisymm
  · refine le_of_sq_le_sq ?_ hc0
    have h1 : singularValue A m ^ 2 = singularValue A m ^ 2 * ‖v‖ ^ 2 := by
      rw [hv, one_pow, mul_one]
    rw [← hc, norm_sq_apply, h1, norm_sq_eq_repr A v, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact pow_le_pow_left₀ (singularValue_nonneg A _)
      (singularValue_antitone A (Nat.lt_succ_iff.1 i.2)) 2
  · have h1 := h (rightBasis A (Fin.last m))
    rwa [norm_rightBasis, (rightBasis A).norm_eq_one, mul_one] at h1

/-- The squares of the singular values add up to the squared Frobenius norm. -/
theorem sum_sq_singularValue (A : Matrix (Fin m) (Fin m) ℝ) :
    ∑ k : Fin m, singularValue A k ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  have h1 : ∀ j : Fin m, ∑ i, A i j ^ 2
      = ∑ k : Fin m, singularValue A k ^ 2 * (rightBasis A k) j ^ 2 := by
    intro j
    have h := norm_sq_apply A (EuclideanSpace.single j 1)
    rw [EuclideanSpace.norm_sq_eq] at h
    simpa [toLpLin_apply, (rightBasis A).repr_apply_apply, EuclideanSpace.inner_single_right]
      using h
  rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h2 : ∑ j, (rightBasis A k) j ^ 2 = 1 := by
    have h3 := EuclideanSpace.norm_sq_eq (rightBasis A k)
    rw [(rightBasis A).norm_eq_one, one_pow] at h3
    simpa using h3.symm
  rw [← Finset.mul_sum, h2, mul_one]

/-- The matrix whose columns are the vectors of an orthonormal basis. -/
noncomputable def columns (b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m))) :
    Matrix (Fin m) (Fin m) ℝ := fun i k => b k i

theorem columns_mem (b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m))) :
    columns b ∈ orthogonalGroup (Fin m) ℝ := by
  rw [mem_orthogonalGroup_iff']
  ext k l
  have h := b.inner_eq_ite k l
  rw [PiLp.inner_apply] at h
  rw [Matrix.mul_apply, Matrix.one_apply, ← h]
  exact Finset.sum_congr rfl fun i _ => by simp [columns, mul_comm]

/-- The singular value decomposition with orthogonal factors. -/
theorem exists_svd (A : Matrix (Fin m) (Fin m) ℝ) :
    ∃ P ∈ orthogonalGroup (Fin m) ℝ, ∃ Q ∈ orthogonalGroup (Fin m) ℝ,
      A = P * diagonal (fun k : Fin m => singularValue A k) * Qᵀ := by
  let s : Set (Fin m) := {k | singularValue A k ≠ 0}
  let w : Fin m → EuclideanSpace ℝ (Fin m) :=
    fun k => (singularValue A k)⁻¹ • toEuclideanLin A (rightBasis A k)
  have hw : Orthonormal ℝ (s.domRestrict w) := by
    rw [orthonormal_iff_ite]
    rintro ⟨k, hk⟩ ⟨l, hl⟩
    have hk' : singularValue A k ≠ 0 := hk
    change inner ℝ (w k) (w l) = _
    simp only [w, inner_smul_left, inner_smul_right, inner_rightBasis, Subtype.mk.injEq]
    split_ifs with h
    · subst h
      simp
      field_simp
    · simp
  obtain ⟨b, hb⟩ := hw.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have hA : ∀ k, toEuclideanLin A (rightBasis A k) = singularValue A k • b k := by
    intro k
    by_cases hk : singularValue A k = 0
    · rw [hk, zero_smul, ← norm_eq_zero, norm_rightBasis, hk]
    · rw [hb k hk]
      simp only [w, smul_smul, mul_inv_cancel₀ hk, one_smul]
  refine ⟨columns b, columns_mem b, columns (rightBasis A), columns_mem _, ?_⟩
  have h1 : A * columns (rightBasis A)
      = columns b * diagonal (fun k : Fin m => singularValue A k) := by
    ext i k
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin m) => v i) (hA k)
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    simpa [toLpLin_apply, mulVec, dotProduct, columns, mul_comm] using h2
  have h3 : columns (rightBasis A) * (columns (rightBasis A))ᵀ = 1 :=
    (mem_orthogonalGroup_iff _ _).1 (columns_mem _)
  rw [← h1, mul_assoc, h3, mul_one]

end General

section Three

theorem transpose_mem {m : ℕ} {O : Matrix (Fin m) (Fin m) ℝ} (hO : O ∈ orthogonalGroup (Fin m) ℝ) :
    Oᵀ ∈ orthogonalGroup (Fin m) ℝ := by
  rw [mem_orthogonalGroup_iff, transpose_transpose]
  exact (mem_orthogonalGroup_iff' _ _).1 hO

/-- An orthogonal matrix is a rotation up to the sign of its last column. -/
theorem exists_rotation {P : Matrix (Fin 3) (Fin 3) ℝ} (hP : P ∈ orthogonalGroup (Fin 3) ℝ) :
    ∃ P' ∈ specialOrthogonalGroup (Fin 3) ℝ, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      P = P' * diagonal ![1, 1, ε] := by
  have hdet : P.det * P.det = 1 := by
    have h := congrArg det ((mem_orthogonalGroup_iff _ _).1 hP)
    rwa [det_mul, det_transpose, det_one] at h
  have hε : P.det = 1 ∨ P.det = -1 := mul_self_eq_one_iff.1 hdet
  have hd : diagonal ![1, 1, P.det] * diagonal ![1, 1, P.det]
      = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext k
    fin_cases k <;> simp [hdet]
  refine ⟨P * diagonal ![1, 1, P.det], ?_, P.det, hε, by rw [mul_assoc, hd, mul_one]⟩
  rw [mem_specialOrthogonalGroup_iff]
  constructor
  · rw [mem_orthogonalGroup_iff, transpose_mul, diagonal_transpose, ← mul_assoc,
      mul_assoc P, hd, mul_one]
    exact (mem_orthogonalGroup_iff _ _).1 hP
  · rw [det_mul, det_diagonal]
    simp [Fin.prod_univ_three, hdet]

/-- The singular value decomposition with rotations, where the last entry carries a sign. -/
theorem exists_svd_rotation (J : Matrix (Fin 3) (Fin 3) ℝ) :
    ∃ P ∈ specialOrthogonalGroup (Fin 3) ℝ, ∃ Q ∈ specialOrthogonalGroup (Fin 3) ℝ,
      ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
        J = P * diagonal ![singularValue J 0, singularValue J 1, ε * singularValue J 2] * Qᵀ := by
  obtain ⟨P, hP, Q, hQ, h⟩ := exists_svd J
  obtain ⟨P', hP', ε, hε, rfl⟩ := exists_rotation hP
  obtain ⟨Q', hQ', δ, hδ, rfl⟩ := exists_rotation hQ
  refine ⟨P', hP', Q', hQ', ε * δ, by
      rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> simp,
    ?_⟩
  conv_lhs => rw [h]
  rw [transpose_mul, diagonal_transpose]
  simp only [mul_assoc]
  congr 1
  simp only [← mul_assoc, diagonal_mul_diagonal]
  congr 2
  funext k
  fin_cases k <;> simp
  ring

theorem norm_apply_sq (J : Matrix (Fin 3) (Fin 3) ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    ‖toEuclideanLin J v‖ ^ 2 = (J 0 0 * v 0 + J 0 1 * v 1 + J 0 2 * v 2) ^ 2
      + (J 1 0 * v 0 + J 1 1 * v 1 + J 1 2 * v 2) ^ 2
      + (J 2 0 * v 0 + J 2 1 * v 1 + J 2 2 * v 2) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_three]

theorem norm_sq_three (v : EuclideanSpace ℝ (Fin 3)) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three]

theorem norm_apply_sq_two (A : Matrix (Fin 2) (Fin 2) ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ‖toEuclideanLin A v‖ ^ 2 = (A 0 0 * v 0 + A 0 1 * v 1) ^ 2
      + (A 1 0 * v 0 + A 1 1 * v 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two]

theorem norm_sq_two (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two]

theorem sigmaMin_eq {J : Matrix (Fin 3) (Fin 3) ℝ} {c : ℝ} (hc0 : 0 ≤ c)
    (h : ∀ v : EuclideanSpace ℝ (Fin 3), c ^ 2 * ‖v‖ ^ 2 ≤ ‖toEuclideanLin J v‖ ^ 2)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ ^ 2 = 1) (hc : ‖toEuclideanLin J v‖ ^ 2 = c ^ 2) :
    sigmaMin J = c := by
  refine singularValue_last (m := 2) (v := v) (fun w => ?_) ?_ ?_
  · refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [mul_pow]
    exact h w
  · exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [hv, one_pow])
  · exact (sq_eq_sq₀ (norm_nonneg _) hc0).1 hc

theorem sigmaMax_eq {J : Matrix (Fin 3) (Fin 3) ℝ} {c : ℝ} (hc0 : 0 ≤ c)
    (h : ∀ v : EuclideanSpace ℝ (Fin 3), ‖toEuclideanLin J v‖ ^ 2 ≤ c ^ 2 * ‖v‖ ^ 2)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ ^ 2 = 1) (hc : ‖toEuclideanLin J v‖ ^ 2 = c ^ 2) :
    singularValue J 0 = c := by
  refine singularValue_first (m := 2) (v := v) (fun w => ?_) ?_ ?_
  · refine le_of_sq_le_sq ?_ (mul_nonneg hc0 (norm_nonneg _))
    rw [mul_pow]
    exact h w
  · exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [hv, one_pow])
  · exact (sq_eq_sq₀ (norm_nonneg _) hc0).1 hc

end Three

section Block

/-- A unit complex number that aligns two given ones. -/
theorem exists_align (p q : ℂ) : ∃ x y : ℝ, x ^ 2 + y ^ 2 = 1 ∧
    ‖p * (x + Complex.I * y) + q * (x - Complex.I * y)‖ = ‖p‖ + ‖q‖ := by
  let θ : ℝ := (q.arg - p.arg) / 2
  refine ⟨Real.cos θ, Real.sin θ, by rw [add_comm, Real.sin_sq_add_cos_sq], ?_⟩
  have h1 : ((Real.cos θ : ℝ) : ℂ) + Complex.I * (Real.sin θ : ℝ)
      = Complex.exp (θ * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin, mul_comm Complex.I]
  have h2 : ((Real.cos θ : ℝ) : ℂ) - Complex.I * (Real.sin θ : ℝ)
      = Complex.exp (-(θ * Complex.I)) := by
    rw [← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos,
      Complex.ofReal_sin]
    ring
  rw [h1, h2]
  have h3 : p * Complex.exp (θ * Complex.I)
      = ‖p‖ * Complex.exp (((q.arg + p.arg) / 2 : ℝ) * Complex.I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I p]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    simp only [θ]
    push_cast
    ring
  have h4 : q * Complex.exp (-(θ * Complex.I))
      = ‖q‖ * Complex.exp (((q.arg + p.arg) / 2 : ℝ) * Complex.I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I q]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    simp only [θ]
    push_cast
    ring
  rw [h3, h4, ← add_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- The largest singular value of the block is twice the sum of the two moduli. -/
theorem singularValue_block (M : Matrix (Fin 3) (Fin 3) ℝ) :
    singularValue (block M) 0 = 2 * (‖flipOpposite M‖ + ‖flipEqual M‖) := by
  have key : ∀ v : EuclideanSpace ℝ (Fin 2), ‖toEuclideanLin (block M) v‖
      = 2 * ‖(starRingEnd ℂ) (flipOpposite M) * (v 0 + Complex.I * v 1)
        + (starRingEnd ℂ) (flipEqual M) * (v 0 - Complex.I * v 1)‖ := by
    intro v
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), norm_apply_sq_two]
    have h := congrArg (fun z : ℂ => ‖z‖ ^ 2) (block_complex M (v 0) (v 1))
    simp only [norm_add_I_mul_sq, norm_mul, Complex.norm_ofNat] at h
    exact h
  obtain ⟨x, y, hxy, h⟩ := exists_align ((starRingEnd ℂ) (flipOpposite M))
    ((starRingEnd ℂ) (flipEqual M))
  rw [Complex.norm_conj, Complex.norm_conj] at h
  refine singularValue_first (m := 1) (v := !₂[x, y]) (fun v => ?_) ?_ ?_
  · rw [key v, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) zero_le_two
    have h1 : ‖(v 0 : ℂ) + Complex.I * v 1‖ = ‖v‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_add_I_mul_sq, norm_sq_two]
    have h2 : ‖(v 0 : ℂ) - Complex.I * v 1‖ = ‖v‖ := by
      have := norm_add_I_mul_sq (v 0) (-(v 1))
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_two]
      simpa [sub_eq_add_neg] using this
    rw [norm_mul, norm_mul, h1, h2, Complex.norm_conj, Complex.norm_conj, add_mul]
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_two]
    simpa using hxy
  · rw [key]
    simpa using h

end Block

end SignFloor
