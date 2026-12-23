/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SignFloor.Attained
public import SignFloor.Conjugation

/-!
# Singular values of the coupling tensors of the usual spin models
-/

@[expose] public section

open Matrix

namespace SignFloor

theorem singularValue_block_le {M : Matrix (Fin 3) (Fin 3) ℝ} {c : ℝ}
    (h : ∀ w : EuclideanSpace ℝ (Fin 3), ‖toEuclideanLin M w‖ ≤ c * ‖w‖) :
    singularValue (block M) 0 ≤ c := by
  let v := rightBasis (block M) 0
  have hv : ‖v‖ = 1 := (rightBasis (block M)).norm_eq_one 0
  have h1 : ‖toEuclideanLin (block M) v‖ = singularValue (block M) 0 := norm_rightBasis _ 0
  have h2 := h !₂[v 0, v 1, 0]
  have h3 : ‖(!₂[v 0, v 1, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_three, one_pow]
    have h4 := norm_sq_two v
    rw [hv] at h4
    simp
    linarith
  rw [h3, mul_one] at h2
  refine le_trans ?_ h2
  rw [← h1, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_apply_sq, norm_apply_sq_two]
  simp [block]
  positivity

theorem norm_smul_one (J₀ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    ‖toEuclideanLin (J₀ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) v‖ = |J₀| * ‖v‖ := by
  rw [map_smul, toLpLin_one, LinearMap.smul_apply, LinearMap.id_apply, norm_smul, Real.norm_eq_abs]

theorem sigmaMin_smul_one (J₀ : ℝ) : sigmaMin (J₀ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = |J₀| := by
  refine sigmaMin_eq (abs_nonneg _) (v := EuclideanSpace.single 0 1) (fun v => ?_) ?_ ?_
  · rw [norm_smul_one, mul_pow]
  · simp
  · rw [norm_smul_one]
    simp

theorem singularValue_block_heisenberg (J₀ : ℝ) {O₁ O₂ : Matrix (Fin 3) (Fin 3) ℝ}
    (h₁ : O₁ ∈ orthogonalGroup (Fin 3) ℝ) (h₂ : O₂ ∈ orthogonalGroup (Fin 3) ℝ) :
    singularValue (block (O₁ᵀ * (J₀ • 1) * O₂)) 0 = |J₀| := by
  apply le_antisymm
  · refine singularValue_block_le fun w => le_of_eq ?_
    rw [mul_assoc, toLpLin_mul_same, LinearMap.comp_apply, norm_orthogonal (transpose_mem h₁),
      toLpLin_mul_same, LinearMap.comp_apply, norm_smul_one, norm_orthogonal h₂]
  · have h := flip_floor (J₀ • 1) O₁ O₂ h₁ h₂
    rw [sigmaMin_smul_one] at h
    rw [singularValue_block]
    linarith

theorem sigmaMin_diagonal (x y z : ℝ) :
    sigmaMin (diagonal ![x, y, z]) = min (min |x| |y|) |z| := by
  have hn : ∀ v : EuclideanSpace ℝ (Fin 3), ‖toEuclideanLin (diagonal ![x, y, z]) v‖ ^ 2
      = |x| ^ 2 * v 0 ^ 2 + |y| ^ 2 * v 1 ^ 2 + |z| ^ 2 * v 2 ^ 2 := by
    intro v
    rw [norm_apply_sq, sq_abs, sq_abs, sq_abs]
    simp
    ring
  set c := min (min |x| |y|) |z|
  have hx : c ≤ |x| := (min_le_left _ _).trans (min_le_left _ _)
  have hy : c ≤ |y| := (min_le_left _ _).trans (min_le_right _ _)
  have hz : c ≤ |z| := min_le_right _ _
  have hc0 : 0 ≤ c := le_min (le_min (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
  have hlow : ∀ v : EuclideanSpace ℝ (Fin 3),
      c ^ 2 * ‖v‖ ^ 2 ≤ ‖toEuclideanLin (diagonal ![x, y, z]) v‖ ^ 2 := by
    intro v
    rw [hn, norm_sq_three]
    have h1 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc0 hx 2) (sq_nonneg (v 0))
    have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc0 hy 2) (sq_nonneg (v 1))
    have h3 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc0 hz 2) (sq_nonneg (v 2))
    linarith
  have hcase : c = |x| ∨ c = |y| ∨ c = |z| := by
    rcases min_choice (min |x| |y|) |z| with h | h
    · rcases min_choice |x| |y| with h' | h'
      · exact Or.inl (h.trans h')
      · exact Or.inr (Or.inl (h.trans h'))
    · exact Or.inr (Or.inr h)
  rcases hcase with h | h | h
  · exact sigmaMin_eq hc0 hlow (v := EuclideanSpace.single 0 1) (by simp) (by rw [hn, h]; simp)
  · exact sigmaMin_eq hc0 hlow (v := EuclideanSpace.single 1 1) (by simp) (by rw [hn, h]; simp)
  · exact sigmaMin_eq hc0 hlow (v := EuclideanSpace.single 2 1) (by simp) (by rw [hn, h]; simp)

section DM

variable (J₀ : ℝ) (D : Fin 3 → ℝ)

theorem dm_entries : J₀ • (1 : Matrix (Fin 3) (Fin 3) ℝ) + crossMatrix D
    = !![J₀, -D 2, D 1; D 2, J₀, -D 0; -D 1, D 0, J₀] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [crossMatrix]

theorem norm_sq_dm (v : EuclideanSpace ℝ (Fin 3)) :
    ‖toEuclideanLin (J₀ • 1 + crossMatrix D) v‖ ^ 2
      = (J₀ ^ 2 + (D 0 ^ 2 + D 1 ^ 2 + D 2 ^ 2)) * ‖v‖ ^ 2
        - (D 0 * v 0 + D 1 * v 1 + D 2 * v 2) ^ 2 := by
  rw [dm_entries, norm_apply_sq, norm_sq_three]
  simp
  ring

theorem exists_unit_orthogonal : ∃ v : EuclideanSpace ℝ (Fin 3), ‖v‖ ^ 2 = 1 ∧
    D 0 * v 0 + D 1 * v 1 + D 2 * v 2 = 0 := by
  by_cases h : D 0 ^ 2 + D 1 ^ 2 = 0
  · have h0 : D 0 = 0 := by nlinarith [sq_nonneg (D 0), sq_nonneg (D 1)]
    exact ⟨EuclideanSpace.single 0 1, by simp, by simp [h0]⟩
  · have hp : 0 < D 0 ^ 2 + D 1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
    have hr := Real.sq_sqrt hp.le
    have hr0 := (Real.sqrt_pos.2 hp).ne'
    refine ⟨!₂[-D 1 / √(D 0 ^ 2 + D 1 ^ 2), D 0 / √(D 0 ^ 2 + D 1 ^ 2), 0], ?_, ?_⟩
    · rw [norm_sq_three]
      simp only [PiLp.toLp_apply, cons_val_zero, cons_val_one, cons_val_two, tail_cons, head_cons]
      rw [div_pow, div_pow, hr, neg_sq, ← add_div, add_comm (D 1 ^ 2), div_self h]
      ring
    · simp
      field_simp
      ring

theorem exists_unit_parallel : ∃ v : EuclideanSpace ℝ (Fin 3), ‖v‖ ^ 2 = 1 ∧
    (D 0 * v 0 + D 1 * v 1 + D 2 * v 2) ^ 2 = D 0 ^ 2 + D 1 ^ 2 + D 2 ^ 2 := by
  by_cases h : D 0 ^ 2 + D 1 ^ 2 + D 2 ^ 2 = 0
  · have h0 : D 0 = 0 := by nlinarith [sq_nonneg (D 0), sq_nonneg (D 1), sq_nonneg (D 2)]
    refine ⟨EuclideanSpace.single 0 1, by simp, ?_⟩
    rw [h]
    simp [h0]
  · have hp : 0 < D 0 ^ 2 + D 1 ^ 2 + D 2 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
    have hr := Real.sq_sqrt hp.le
    have hr0 := Real.sqrt_pos.2 hp
    set r := √(D 0 ^ 2 + D 1 ^ 2 + D 2 ^ 2)
    refine ⟨!₂[D 0 / r, D 1 / r, D 2 / r], ?_, ?_⟩
    · rw [norm_sq_three]
      simp only [PiLp.toLp_apply, cons_val_zero, cons_val_one, cons_val_two, tail_cons, head_cons]
      rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, hr, div_self h]
    · have h1 : D 0 * (D 0 / r) + D 1 * (D 1 / r) + D 2 * (D 2 / r) = r := by
        field_simp
        linarith
      simp only [PiLp.toLp_apply, cons_val_zero, cons_val_one, cons_val_two, tail_cons, head_cons]
      rw [h1, hr]

theorem dm_max : singularValue (J₀ • 1 + crossMatrix D) 0
    = √(J₀ ^ 2 + (D 0 ^ 2 + D 1 ^ 2 + D 2 ^ 2)) := by
  obtain ⟨v, hv, h0⟩ := exists_unit_orthogonal D
  refine sigmaMax_eq (Real.sqrt_nonneg _) (fun w => ?_) hv ?_
  · rw [norm_sq_dm, Real.sq_sqrt (by positivity)]
    linarith [sq_nonneg (D 0 * w 0 + D 1 * w 1 + D 2 * w 2)]
  · rw [norm_sq_dm, Real.sq_sqrt (by positivity), hv, h0]
    ring

theorem dm_min : sigmaMin (J₀ • 1 + crossMatrix D) = |J₀| := by
  obtain ⟨v, hv, h0⟩ := exists_unit_parallel D
  refine sigmaMin_eq (abs_nonneg _) (fun w => ?_) hv ?_
  · rw [norm_sq_dm, sq_abs, norm_sq_three]
    nlinarith [sq_nonneg (D 0 * w 1 - D 1 * w 0), sq_nonneg (D 0 * w 2 - D 2 * w 0),
      sq_nonneg (D 1 * w 2 - D 2 * w 1)]
  · rw [norm_sq_dm, sq_abs, hv, h0]
    ring

theorem dm_middle : singularValue (J₀ • 1 + crossMatrix D) 1
    = √(J₀ ^ 2 + (D 0 ^ 2 + D 1 ^ 2 + D 2 ^ 2)) := by
  have h := sum_sq_singularValue (J₀ • 1 + crossMatrix D)
  have h0 : singularValue (J₀ • 1 + crossMatrix D) 0 ^ 2
      = J₀ ^ 2 + (D 0 ^ 2 + D 1 ^ 2 + D 2 ^ 2) := by
    rw [dm_max, Real.sq_sqrt (by positivity)]
  have h2 : singularValue (J₀ • 1 + crossMatrix D) 2 ^ 2 = J₀ ^ 2 := by
    change sigmaMin _ ^ 2 = _
    rw [dm_min, sq_abs]
  rw [Fin.sum_univ_three] at h
  change singularValue _ 0 ^ 2 + singularValue _ 1 ^ 2 + singularValue _ 2 ^ 2 = _ at h
  rw [h0, h2, dm_entries] at h
  simp [Fin.sum_univ_three] at h
  rw [← sq_eq_sq₀ (singularValue_nonneg _ _) (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity),
    dm_entries]
  linarith

end DM

theorem sigmaMin_of_rank {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.rank ≤ 2) : sigmaMin J = 0 := by
  have hdet : J.det = 0 := by
    by_contra h
    have h1 := rank_of_isUnit J ((isUnit_iff_isUnit_det J).2 (isUnit_iff_ne_zero.2 h))
    rw [Fintype.card_fin] at h1
    omega
  obtain ⟨v, hv, hJv⟩ := exists_mulVec_eq_zero_iff.2 hdet
  let w : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 v
  have hw : w ≠ 0 := by
    intro h
    exact hv (congrArg WithLp.ofLp h)
  have hJw : toEuclideanLin J w = 0 := by
    rw [toLpLin_apply]
    change WithLp.toLp 2 (J *ᵥ v) = 0
    rw [hJv]
    rfl
  refine sigmaMin_eq le_rfl (v := (‖w‖)⁻¹ • w) (fun x => ?_) ?_ ?_
  · simp
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw), one_pow]
  · rw [map_smul, hJw]
    simp

theorem rank_diagonal_le {w : Fin 3 → ℝ} (k : Fin 3) (hk : w k = 0) : (diagonal w).rank ≤ 2 := by
  rw [rank_diagonal]
  have h := Fintype.card_subtype_lt (p := fun i => w i ≠ 0) (x := k) (by simp [hk])
  rw [Fintype.card_fin] at h
  omega

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem bond_add (i j : V) (J K : Matrix (Fin 3) (Fin 3) ℝ) :
    bond i j (J + K) = bond i j J + bond i j K := by
  unfold bond
  simp only [← Finset.sum_add_distrib, Matrix.add_apply, Complex.ofReal_add, add_smul]

theorem bond_dm {i j : V} (hij : i ≠ j) (J₀ : ℝ) (D : Fin 3 → ℝ) :
    bond i j (J₀ • 1 + crossMatrix D)
      = (J₀ : ℂ) • ∑ μ, spin i μ * spin j μ
        + ((D 0 : ℂ) • (spin j 1 * spin i 2 - spin j 2 * spin i 1)
          + (D 1 : ℂ) • (spin j 2 * spin i 0 - spin j 0 * spin i 2)
          + (D 2 : ℂ) • (spin j 0 * spin i 1 - spin j 1 * spin i 0)) := by
  rw [dm_entries]
  unfold bond
  simp only [spin_mul_comm hij.symm, Fin.sum_univ_three]
  simp
  module

theorem conjugation_dm (J₀ : ℝ) (D : Fin 3 → ℝ) :
    diagonal conjugationSign * (J₀ • 1 + crossMatrix D) * diagonal conjugationSign
      = J₀ • 1 + crossMatrix ![-D 0, D 1, -D 2] := by
  rw [dm_entries, dm_entries]
  ext i j
  rw [mul_diagonal, diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [conjugationSign]

end SignFloor
