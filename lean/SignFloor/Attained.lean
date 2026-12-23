/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SignFloor.Rotation
public import SignFloor.Singular

/-!
# The interlacing floor is attained
-/

@[expose] public section

open Matrix

namespace SignFloor

theorem block_attained {J P Q O₁ O₂ : Matrix (Fin 3) (Fin 3) ℝ}
    (hP : P ∈ orthogonalGroup (Fin 3) ℝ) (hQ : Q ∈ orthogonalGroup (Fin 3) ℝ)
    (hO₁ : O₁ ∈ orthogonalGroup (Fin 3) ℝ) (hO₂ : O₂ ∈ orthogonalGroup (Fin 3) ℝ)
    {d₀ d₁ d₂ : ℝ} (hJ : J = P * diagonal ![d₀, d₁, d₂] * Qᵀ)
    (h₁ : ∀ μ, O₁ μ 2 = P μ 0) (h₂ : ∀ μ, O₂ μ 2 = Q μ 1) :
    singularValue (block (O₁ᵀ * J * O₂)) 0 = |d₂| := by
  obtain ⟨A, hA⟩ : ∃ A, A = O₁ᵀ * P := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = Qᵀ * O₂ := ⟨_, rfl⟩
  have hAm : A ∈ orthogonalGroup (Fin 3) ℝ := hA ▸ mul_mem (transpose_mem hO₁) hP
  have hBm : B ∈ orthogonalGroup (Fin 3) ℝ := hB ▸ mul_mem (transpose_mem hQ) hO₂
  have hM : O₁ᵀ * J * O₂ = A * diagonal ![d₀, d₁, d₂] * B := by
    rw [hJ, hA, hB]
    simp only [mul_assoc]
  have hPP := congrFun (congrFun ((mem_orthogonalGroup_iff' _ _).1 hP) 0) 0
  have hQQ := congrFun (congrFun ((mem_orthogonalGroup_iff' _ _).1 hQ) 1) 1
  have a20 : A 2 0 = 1 := by
    rw [hA, Matrix.mul_apply]
    simpa [Matrix.mul_apply, Fin.sum_univ_three, h₁] using hPP
  have b12 : B 1 2 = 1 := by
    rw [hB, Matrix.mul_apply]
    simpa [Matrix.mul_apply, Fin.sum_univ_three, h₂] using hQQ
  have a1 := congrFun (congrFun ((mem_orthogonalGroup_iff' _ _).1 hAm) 0) 0
  have a2 := congrFun (congrFun ((mem_orthogonalGroup_iff _ _).1 hAm) 2) 2
  have a3 := congrFun (congrFun ((mem_orthogonalGroup_iff' _ _).1 hAm) 2) 2
  have b1 := congrFun (congrFun ((mem_orthogonalGroup_iff _ _).1 hBm) 1) 1
  have b2 := congrFun (congrFun ((mem_orthogonalGroup_iff' _ _).1 hBm) 2) 2
  have b3 := congrFun (congrFun ((mem_orthogonalGroup_iff _ _).1 hBm) 2) 2
  simp only [Matrix.mul_apply, Fin.sum_univ_three, transpose_apply, Matrix.one_apply_eq]
    at a1 a2 a3 b1 b2 b3
  rw [a20] at a1 a2
  rw [b12] at b1 b2
  obtain ⟨a00, a10⟩ := mul_self_add_mul_self_eq_zero.1
    (show A 0 0 * A 0 0 + A 1 0 * A 1 0 = 0 by linarith)
  obtain ⟨-, a22⟩ := mul_self_add_mul_self_eq_zero.1
    (show A 2 1 * A 2 1 + A 2 2 * A 2 2 = 0 by linarith)
  obtain ⟨b10, b11⟩ := mul_self_add_mul_self_eq_zero.1
    (show B 1 0 * B 1 0 + B 1 1 * B 1 1 = 0 by linarith)
  obtain ⟨-, b22⟩ := mul_self_add_mul_self_eq_zero.1
    (show B 0 2 * B 0 2 + B 2 2 * B 2 2 = 0 by linarith)
  rw [a22] at a3
  rw [b22] at b3
  have hE : ∀ x y : Fin 2, block (O₁ᵀ * J * O₂) x y
      = d₂ * (A x.castSucc 2 * B 2 y.castSucc) := by
    intro x y
    rw [hM]
    unfold block
    rw [submatrix_apply, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Fin.sum_univ_three]
    fin_cases x <;> fin_cases y <;> simp [a00, a10, b10, b11] <;> ring
  have key : ∀ v : EuclideanSpace ℝ (Fin 2), ‖toEuclideanLin (block (O₁ᵀ * J * O₂)) v‖ ^ 2
      = d₂ ^ 2 * (B 2 0 * v 0 + B 2 1 * v 1) ^ 2 := by
    intro v
    rw [norm_apply_sq_two, hE, hE, hE, hE]
    simp only [Fin.castSucc_zero, Fin.castSucc_one]
    linear_combination (d₂ ^ 2 * (B 2 0 * v 0 + B 2 1 * v 1) ^ 2) * a3
  refine singularValue_first (m := 1) (v := !₂[B 2 0, B 2 1]) (fun v => ?_) ?_ ?_
  · refine le_of_sq_le_sq ?_ (by positivity)
    rw [key, mul_pow, sq_abs, norm_sq_two]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    nlinarith [sq_nonneg (B 2 0 * v 1 - B 2 1 * v 0)]
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_two]
    simp
    linarith
  · rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), key, sq_abs]
    simp
    have : B 2 0 * B 2 0 + B 2 1 * B 2 1 = 1 := by linarith
    rw [this]
    simp

/-- Every unit vector is the image of the third axis under the rotation of some `u ∈ SU(2)`. -/
theorem exists_su2_axis (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) :
    ∃ u : specialUnitaryGroup (Fin 2) ℂ, ∀ μ, adjointRotation u.1 μ 2 = n μ := by
  have mk : ∀ a₁ b₁ b₂ : ℝ, a₁ ^ 2 + b₁ ^ 2 + b₂ ^ 2 = 1 →
      !![(⟨a₁, 0⟩ : ℂ), ⟨-b₁, b₂⟩; ⟨b₁, b₂⟩, ⟨a₁, -0⟩] ∈ specialUnitaryGroup (Fin 2) ℂ := by
    intro a₁ b₁ b₂ h
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
    · rw [det_fin_two]
      apply Complex.ext <;> simp <;> linarith
  by_cases h3 : n 2 = -1
  · have h0 : n 0 = 0 := by rw [h3] at hn; nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)]
    have h1 : n 1 = 0 := by rw [h3] at hn; nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)]
    refine ⟨⟨_, mk 0 1 0 (by norm_num)⟩, fun μ => ?_⟩
    rw [adjointRotation_eq rfl]
    fin_cases μ <;> simp [h0, h1, h3]
  · have hpos : 0 < 1 + n 2 := by
      have h4 : n 2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)]
      have h5 : -1 ≤ n 2 := by nlinarith
      rcases h5.lt_or_eq with h6 | h6
      · linarith
      · exact absurd h6.symm h3
    obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 = (1 + n 2) / 2 :=
      ⟨√((1 + n 2) / 2), Real.sqrt_pos.2 (by positivity), Real.sq_sqrt (by positivity)⟩
    have hsum : (n 0 / (2 * r)) ^ 2 + (n 1 / (2 * r)) ^ 2 = (1 - n 2) / 2 := by
      rw [div_pow, div_pow, ← add_div, mul_pow, hr, div_eq_iff (by positivity)]
      linear_combination hn
    refine ⟨⟨_, mk r (n 0 / (2 * r)) (n 1 / (2 * r)) (by linarith)⟩, fun μ => ?_⟩
    rw [adjointRotation_eq rfl]
    fin_cases μ
    · simp
      field_simp
    · simp
      field_simp
    · simp
      linarith

/-- For every coupling tensor some rotations of the two sites attain the floor. -/
theorem exists_floor_attained (J : Matrix (Fin 3) (Fin 3) ℝ) :
    ∃ u v : specialUnitaryGroup (Fin 2) ℂ,
      ‖flipEqual ((adjointRotation u.1)ᵀ * J * adjointRotation v.1)‖
        + ‖flipOpposite ((adjointRotation u.1)ᵀ * J * adjointRotation v.1)‖
        = 1 / 2 * sigmaMin J := by
  obtain ⟨P, hP, Q, hQ, ε, hε, hJ⟩ := exists_svd_rotation J
  have hP' := (mem_specialOrthogonalGroup_iff.1 hP).1
  have hQ' := (mem_specialOrthogonalGroup_iff.1 hQ).1
  have hPP := congrFun (congrFun ((mem_orthogonalGroup_iff' _ _).1 hP') 0) 0
  have hQQ := congrFun (congrFun ((mem_orthogonalGroup_iff' _ _).1 hQ') 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_three, transpose_apply, Matrix.one_apply_eq]
    at hPP hQQ
  obtain ⟨u, hu⟩ := exists_su2_axis (fun μ => P μ 0) (by linarith)
  obtain ⟨v, hv⟩ := exists_su2_axis (fun μ => Q μ 1) (by linarith)
  refine ⟨u, v, ?_⟩
  have h := block_attained hP' hQ' (mem_specialOrthogonalGroup_iff.1 (adjointRotation_mem u)).1
    (mem_specialOrthogonalGroup_iff.1 (adjointRotation_mem v)).1 hJ hu hv
  rw [singularValue_block] at h
  have h2 : |ε * singularValue J 2| = sigmaMin J := by
    have h3 : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
    rw [abs_mul, h3, one_mul, abs_of_nonneg (singularValue_nonneg J 2)]
    rfl
  rw [h2] at h
  linarith

end SignFloor
