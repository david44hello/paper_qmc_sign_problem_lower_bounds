/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SignFloor.Cluster.Matching

/-!
# Two spins: singlet nullification and the Fourier basis of the triplets
-/

@[expose] public section

open Matrix
open scoped Kronecker

namespace SignFloor

theorem sum_pair {R : Type*} [AddCommMonoid R] (f : Config (Fin 2) → R) :
    ∑ s, f s = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
  rw [← (finTwoArrowEquiv (Fin 2)).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, finTwoArrowEquiv_symm_apply]
  rw [← add_assoc]

section BlochFormula

variable (U : Op (Fin 2)) (α : Config (Fin 2))

theorem rotated_diag (H : Op (Fin 2)) : rotated U H α α
    = ∑ s, ∑ t, (starRingEnd ℂ) (U s α) * H s t * U t α := by
  unfold rotated
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  rfl

theorem onSite_zero_apply (a : Matrix (Fin 2) (Fin 2) ℂ) (p q r s : Fin 2) :
    onSite (0 : Fin 2) a ![p, q] ![r, s] = if q = s then a p r else 0 := by
  rw [onSite_apply]
  congr 1
  simp [Fin.forall_fin_two]

theorem onSite_one_apply (a : Matrix (Fin 2) (Fin 2) ℂ) (p q r s : Fin 2) :
    onSite (1 : Fin 2) a ![p, q] ![r, s] = if p = r then a q s else 0 := by
  rw [onSite_apply]
  congr 1
  simp [Fin.forall_fin_two]

theorem bloch_zero : bloch U 0 α =
    ![2 * ((starRingEnd ℂ) (U ![0, 0] α) * U ![1, 0] α
        + (starRingEnd ℂ) (U ![0, 1] α) * U ![1, 1] α).re,
      2 * ((starRingEnd ℂ) (U ![0, 0] α) * U ![1, 0] α
        + (starRingEnd ℂ) (U ![0, 1] α) * U ![1, 1] α).im,
      Complex.normSq (U ![0, 0] α) + Complex.normSq (U ![0, 1] α)
        - Complex.normSq (U ![1, 0] α) - Complex.normSq (U ![1, 1] α)] := by
  funext μ
  unfold bloch
  rw [rotated_diag]
  simp only [sum_pair, onSite_zero_apply]
  fin_cases μ <;> simp [pauli, Complex.normSq_apply] <;> ring

theorem bloch_one : bloch U 1 α =
    ![2 * ((starRingEnd ℂ) (U ![0, 0] α) * U ![0, 1] α
        + (starRingEnd ℂ) (U ![1, 0] α) * U ![1, 1] α).re,
      2 * ((starRingEnd ℂ) (U ![0, 0] α) * U ![0, 1] α
        + (starRingEnd ℂ) (U ![1, 0] α) * U ![1, 1] α).im,
      Complex.normSq (U ![0, 0] α) - Complex.normSq (U ![0, 1] α)
        + Complex.normSq (U ![1, 0] α) - Complex.normSq (U ![1, 1] α)] := by
  funext μ
  unfold bloch
  rw [rotated_diag]
  simp only [sum_pair, onSite_one_apply]
  fin_cases μ <;> simp [pauli, Complex.normSq_apply] <;> ring

end BlochFormula

section Nullification

theorem spin_one_inequality (x y z w : ℂ)
    (h : Complex.normSq x + Complex.normSq y + Complex.normSq z + Complex.normSq w = 1) :
    (2 * ((starRingEnd ℂ) x * z + (starRingEnd ℂ) y * w).re
        + 2 * ((starRingEnd ℂ) x * y + (starRingEnd ℂ) z * w).re) ^ 2
      + (2 * ((starRingEnd ℂ) x * z + (starRingEnd ℂ) y * w).im
        + 2 * ((starRingEnd ℂ) x * y + (starRingEnd ℂ) z * w).im) ^ 2
      + ((Complex.normSq x + Complex.normSq y - Complex.normSq z - Complex.normSq w)
        + (Complex.normSq x - Complex.normSq y + Complex.normSq z - Complex.normSq w)) ^ 2
      ≤ 4 * (1 - Complex.normSq (y - z) / 2) := by
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  obtain ⟨z1, z2⟩ := z
  obtain ⟨w1, w2⟩ := w
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im] at h ⊢
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = x1 * x1 + x2 * x2 + (w1 * w1 + w2 * w2)
    + ((y1 + z1) * (y1 + z1) + (y2 + z2) * (y2 + z2)) / 2 := ⟨_, rfl⟩
  have hT1 : 1 - ((y1 - z1) * (y1 - z1) + (y2 - z2) * (y2 - z2)) / 2 = T := by
    rw [hT]
    linear_combination -h
  have hT0 : 0 ≤ T := by
    rw [hT]
    have h1 := mul_self_nonneg x1
    have h2 := mul_self_nonneg x2
    have h3 := mul_self_nonneg w1
    have h4 := mul_self_nonneg w2
    have h5 := mul_self_nonneg (y1 + z1)
    have h6 := mul_self_nonneg (y2 + z2)
    linarith
  have hT2 : T ≤ 1 := by
    rw [← hT1]
    linarith [mul_self_nonneg (y1 - z1), mul_self_nonneg (y2 - z2)]
  rw [hT1]
  have hT3 : 4 * T ^ 2 ≤ 4 * T := by
    have := mul_nonneg hT0 (sub_nonneg.2 hT2)
    linarith [this, sq T, mul_sub T 1 T]
  refine le_trans ?_ hT3
  rw [← sub_nonneg]
  have key : 4 * T ^ 2 - ((2 * (x1 * z1 - -x2 * z2 + (y1 * w1 - -y2 * w2))
        + 2 * (x1 * y1 - -x2 * y2 + (z1 * w1 - -z2 * w2))) ^ 2
      + (2 * (x1 * z2 + -x2 * z1 + (y1 * w2 + -y2 * w1))
        + 2 * (x1 * y2 + -x2 * y1 + (z1 * w2 + -z2 * w1))) ^ 2
      + ((x1 * x1 + x2 * x2 + (y1 * y1 + y2 * y2) - (z1 * z1 + z2 * z2) - (w1 * w1 + w2 * w2))
        + (x1 * x1 + x2 * x2 - (y1 * y1 + y2 * y2) + (z1 * z1 + z2 * z2)
          - (w1 * w1 + w2 * w2))) ^ 2)
      = 4 * ((2 * (x1 * w1 - x2 * w2) - ((y1 + z1) ^ 2 - (y2 + z2) ^ 2) / 2) ^ 2
        + (2 * (x1 * w2 + x2 * w1) - (y1 + z1) * (y2 + z2)) ^ 2) := by
    rw [hT]
    ring
  rw [key]
  positivity

/-- Singlet nullification: the Gram matrix of the total spin of two sites has trace at most `3`. -/
theorem trace_gram_pair_le {U : Op (Fin 2)} (hU : U ∈ unitaryGroup (Config (Fin 2)) ℂ) :
    ∑ a, ∑ a', trace (gram U a a') ≤ 3 := by
  have hcol : ∀ α, Complex.normSq (U ![0, 0] α) + Complex.normSq (U ![0, 1] α)
      + Complex.normSq (U ![1, 0] α) + Complex.normSq (U ![1, 1] α) = 1 := by
    intro α
    have h := congrFun (congrFun (mem_unitaryGroup_iff'.1 hU) α) α
    rw [Matrix.mul_apply, sum_pair, Matrix.one_apply_eq] at h
    simp only [star_apply, RCLike.star_def, ← Complex.normSq_eq_conj_mul_self] at h
    exact_mod_cast h
  have hrow : ∀ s t, ∑ α, U s α * (starRingEnd ℂ) (U t α) = if s = t then 1 else 0 := by
    intro s t
    have h := congrFun (congrFun (mem_unitaryGroup_iff.1 hU) s) t
    rwa [Matrix.mul_apply, Matrix.one_apply] at h
  have hdiff : ∑ α, Complex.normSq (U ![0, 1] α - U ![1, 0] α) = 2 := by
    have h1 : ((∑ α, Complex.normSq (U ![0, 1] α - U ![1, 0] α) : ℝ) : ℂ) = 2 := by
      push_cast
      have h2 : ∀ α, ((Complex.normSq (U ![0, 1] α - U ![1, 0] α) : ℝ) : ℂ)
          = U ![0, 1] α * (starRingEnd ℂ) (U ![0, 1] α)
            - U ![0, 1] α * (starRingEnd ℂ) (U ![1, 0] α)
            - U ![1, 0] α * (starRingEnd ℂ) (U ![0, 1] α)
            + U ![1, 0] α * (starRingEnd ℂ) (U ![1, 0] α) := by
        intro α
        rw [← Complex.mul_conj, map_sub]
        ring
      simp only [h2, Finset.sum_add_distrib, Finset.sum_sub_distrib, hrow]
      have n1 : (![0, 1] : Config (Fin 2)) ≠ ![1, 0] := by decide
      simp [n1, n1.symm]
      norm_num
    exact_mod_cast h1
  have h3 : ∑ a, ∑ a', trace (gram U a a')
      = 1 / 4 * ∑ α, ∑ μ, (bloch U 0 α μ + bloch U 1 α μ) ^ 2 := by
    simp only [Fin.sum_univ_two, trace_gram, Fintype.card_fin]
    rw [← mul_add, ← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    congr 1
    · norm_num
    · refine Finset.sum_congr rfl fun α _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun μ _ => by ring
  have h4 : ∑ α, ∑ μ, (bloch U 0 α μ + bloch U 1 α μ) ^ 2
      ≤ ∑ α, 4 * (1 - Complex.normSq (U ![0, 1] α - U ![1, 0] α) / 2) := by
    refine Finset.sum_le_sum fun α _ => ?_
    rw [Fin.sum_univ_three, bloch_zero, bloch_one]
    exact spin_one_inequality _ _ _ _ (hcol α)
  have h5 : ∑ α, 4 * (1 - Complex.normSq (U ![0, 1] α - U ![1, 0] α) / 2) = 12 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div, hdiff]
    simp
    norm_num
  rw [h3]
  linarith

end Nullification

section Fourier

theorem omega_eq : omega = ⟨-1 / 2, √3 / 2⟩ := by
  unfold omega
  have h : (2 * Real.pi * Complex.I / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have h2 : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, h2, Real.cos_pi_sub,
    Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  apply Complex.ext <;> simp
  norm_num

theorem omega_sq_eq : omega ^ 2 = ⟨-1 / 2, -(√3 / 2)⟩ := by
  rw [omega_eq, sq]
  have h := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  apply Complex.ext
  · simp
    nlinarith
  · simp
    ring

theorem omega_four_eq : (omega ^ 2) ^ 2 = omega := by
  rw [omega_sq_eq, omega_eq, sq]
  have h := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  apply Complex.ext
  · simp
    nlinarith
  · simp
    ring

/-- The Fourier columns with a phase `ζ`. -/
theorem fourier_products {ζ : ℂ} (hζ : Complex.normSq ζ = 1) :
    (starRingEnd ℂ) ((1 / √3 : ℝ) : ℂ) * (((1 / √3 : ℝ) : ℂ) * (ζ / (√2 : ℝ)))
      + (starRingEnd ℂ) (((1 / √3 : ℝ) : ℂ) * (ζ / (√2 : ℝ))) * (((1 / √3 : ℝ) : ℂ) * ζ ^ 2)
      = ((√2 / 3 : ℝ) : ℂ) * ζ := by
  have h3 : ((√3 : ℝ) : ℂ) * ((√3 : ℝ) : ℂ) = 3 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have h2 : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have n3 : ((√3 : ℝ) : ℂ) ≠ 0 := by simp
  have n2 : ((√2 : ℝ) : ℂ) ≠ 0 := by simp
  have hz : (starRingEnd ℂ) ζ * ζ = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, hζ, Complex.ofReal_one]
  have hz2 : (starRingEnd ℂ) ζ * ζ ^ 2 = ζ := by
    rw [sq, ← mul_assoc, hz, one_mul]
  simp only [map_mul, map_div₀, Complex.conj_ofReal]
  push_cast
  field_simp
  linear_combination (3 : ℂ) * hz2 - ζ * ((√2 : ℝ) : ℂ) ^ 2 * h3 - 3 * ζ * h2

end Fourier

end SignFloor
