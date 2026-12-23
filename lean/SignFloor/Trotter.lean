/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib

/-!
# The product formula for matrix exponentials
-/

@[expose] public section

open Matrix Filter Topology NormedSpace
open scoped Nat

namespace SignFloor

section Banach

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]

theorem norm_exp_le_exp_norm [NormOneClass 𝔸] [CompleteSpace 𝔸] (x : 𝔸) :
    ‖exp x‖ ≤ Real.exp ‖x‖ := by
  have h1 := exp_series_hasSum_exp' (𝕂 := ℂ) x
  have h2 : HasSum (fun k : ℕ => (k ! : ℝ)⁻¹ • ‖x‖ ^ k) (Real.exp ‖x‖) := by
    rw [Real.exp_eq_exp_ℝ]
    exact exp_series_hasSum_exp' (𝕂 := ℝ) ‖x‖
  rw [← h1.tsum_eq]
  refine tsum_of_norm_bounded h2 fun k => ?_
  rw [norm_smul, norm_inv, Complex.norm_natCast, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (norm_pow_le x k) (by positivity)

omit [NormedAlgebra ℂ 𝔸] in
/-- Powers of two elements of norm at most `M` differ by at most `k M^(k-1)` times the distance. -/
theorem norm_pow_sub_pow_le_of_norm_le [NormOneClass 𝔸] {S T : 𝔸} {M : ℝ} (hM : 1 ≤ M)
    (hS : ‖S‖ ≤ M) (hT : ‖T‖ ≤ M) (k : ℕ) : ‖S ^ k - T ^ k‖ ≤ k * ‖S - T‖ * M ^ k := by
  have h0 : 0 ≤ M := zero_le_one.trans hM
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : S ^ (k + 1) - T ^ (k + 1) = (S ^ k - T ^ k) * S + T ^ k * (S - T) := by
      rw [pow_succ, pow_succ]
      noncomm_ring
    have h2 : ‖T ^ k‖ ≤ M ^ (k + 1) :=
      ((norm_pow_le T k).trans (pow_le_pow_left₀ (norm_nonneg _) hT k)).trans
        (pow_le_pow_right₀ hM k.le_succ)
    calc ‖S ^ (k + 1) - T ^ (k + 1)‖ ≤ ‖S ^ k - T ^ k‖ * ‖S‖ + ‖T ^ k‖ * ‖S - T‖ := by
          rw [h1]
          exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ (k * ‖S - T‖ * M ^ k) * M + M ^ (k + 1) * ‖S - T‖ := by
          gcongr
      _ = ((k + 1 : ℕ) : ℝ) * ‖S - T‖ * M ^ (k + 1) := by
          push_cast
          ring

theorem tendsto_mul_norm_exp_sub [CompleteSpace 𝔸] (A B : 𝔸) :
    Tendsto (fun L : ℕ => (L : ℝ) * ‖exp ((1 / (L : ℂ)) • A) * exp ((1 / (L : ℂ)) • B)
      - exp ((1 / (L : ℂ)) • (A + B))‖) atTop (𝓝 0) := by
  have hd : HasDerivAt (fun z : ℂ => exp (z • A) * exp (z • B) - exp (z • (A + B))) 0 0 := by
    have h1 := ((hasDerivAt_exp_smul_const (𝕂 := ℂ) A 0).mul
      (hasDerivAt_exp_smul_const (𝕂 := ℂ) B 0)).sub (hasDerivAt_exp_smul_const (𝕂 := ℂ) (A + B) 0)
    exact h1.congr_deriv (by simp)
  have h2 : Tendsto (fun L : ℕ => 1 / (L : ℂ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℂ), ?_⟩
    filter_upwards [eventually_gt_atTop 0] with L hL
    simpa using hL.ne'
  have h3 := ((hasDerivAt_iff_tendsto_slope.1 hd).comp h2).norm
  rw [norm_zero] at h3
  refine h3.congr fun L => ?_
  simp [slope_def_module, norm_smul]

/-- The product formula in a Banach algebra. -/
theorem tendsto_exp_mul_exp_pow [NormOneClass 𝔸] [CompleteSpace 𝔸] (A B : 𝔸) :
    Tendsto (fun L : ℕ => (exp ((1 / (L : ℂ)) • A) * exp ((1 / (L : ℂ)) • B)) ^ L) atTop
      (𝓝 (exp (A + B))) := by
  let : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℂ 𝔸
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 := (tendsto_mul_norm_exp_sub A B).mul_const (Real.exp (‖A‖ + ‖B‖))
  rw [zero_mul] at h1
  refine squeeze_zero' (Eventually.of_forall fun L => norm_nonneg _) ?_ h1
  filter_upwards [eventually_gt_atTop 0] with L hL
  have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have hL'' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hn : ∀ X : 𝔸, ‖(1 / (L : ℂ)) • X‖ = ‖X‖ / L := fun X => by
    rw [norm_smul, norm_div, norm_one, Complex.norm_natCast, one_div, inv_mul_eq_div]
  have hT : exp (A + B) = exp ((1 / (L : ℂ)) • (A + B)) ^ L := by
    rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      mul_one_div_cancel hL'', one_smul]
  have hM : Real.exp ((‖A‖ + ‖B‖) / L) ^ L = Real.exp (‖A‖ + ‖B‖) := by
    rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hL']
  rw [hT, ← hM]
  refine norm_pow_sub_pow_le_of_norm_le (Real.one_le_exp (by positivity)) ?_ ?_ L
  · refine (norm_mul_le _ _).trans ?_
    rw [add_div, Real.exp_add, ← hn A, ← hn B]
    gcongr <;> exact norm_exp_le_exp_norm _
  · refine (norm_exp_le_exp_norm _).trans ?_
    rw [hn]
    gcongr
    exact norm_add_le _ _

end Banach

/-- The product formula for matrix exponentials. -/
theorem tendsto_trotter {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ) :
    Tendsto (fun L : ℕ => (exp ((1 / (L : ℂ)) • A) * exp ((1 / (L : ℂ)) • B)) ^ L) atTop
      (𝓝 (exp (A + B))) := by
  rcases isEmpty_or_nonempty n with h | h
  · exact tendsto_const_nhds.congr fun L => Subsingleton.elim _ _
  · let : NormedRing (Matrix n n ℂ) := Matrix.linftyOpNormedRing
    let : NormedAlgebra ℂ (Matrix n n ℂ) := Matrix.linftyOpNormedAlgebra
    have : NormOneClass (Matrix n n ℂ) := Matrix.linfty_opNormOneClass
    exact tendsto_exp_mul_exp_pow A B

end SignFloor
