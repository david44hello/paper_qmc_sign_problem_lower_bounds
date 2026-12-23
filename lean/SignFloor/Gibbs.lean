/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SignFloor.Spectral

/-!
# Traces of exponentials and the Gibbs variational principle
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace SignFloor

variable {n : Type*} [Fintype n] [DecidableEq n]

section Diagonal

/-- The Hermitian matrix with eigenvalues `d` and eigenvectors the columns of `W`. -/
noncomputable def ofEigen (W : Matrix n n ℂ) (d : n → ℝ) : Matrix n n ℂ :=
  W * diagonal (fun i => (d i : ℂ)) * Wᴴ

theorem exists_ofEigen {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    ∃ W ∈ unitaryGroup n ℂ, A = ofEigen W hA.eigenvalues :=
  ⟨hA.eigenvectorUnitary, hA.eigenvectorUnitary.2, by
    conv_lhs => rw [hA.spectral_theorem]
    rfl⟩

theorem ofEigen_smul (W : Matrix n n ℂ) (d : n → ℝ) (t : ℝ) :
    (t : ℂ) • ofEigen W d = ofEigen W fun i => t * d i := by
  unfold ofEigen
  rw [← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2
  ext i j
  by_cases h : i = j <;> simp [h]

theorem unitary_inv {W : Matrix n n ℂ} (hW : W ∈ unitaryGroup n ℂ) : W⁻¹ = Wᴴ :=
  inv_eq_right_inv (mem_unitaryGroup_iff.1 hW)

theorem unitary_isUnit {W : Matrix n n ℂ} (hW : W ∈ unitaryGroup n ℂ) : IsUnit W :=
  IsUnit.of_mul_eq_one _ (mem_unitaryGroup_iff.1 hW)

theorem exp_ofEigen {W : Matrix n n ℂ} (hW : W ∈ unitaryGroup n ℂ) (d : n → ℝ) :
    NormedSpace.exp (ofEigen W d) = ofEigen W fun i => Real.exp (d i) := by
  unfold ofEigen
  rw [← unitary_inv hW, exp_conj _ _ (unitary_isUnit hW), exp_diagonal]
  congr 3
  funext i
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]

theorem trace_ofEigen {W : Matrix n n ℂ} (hW : W ∈ unitaryGroup n ℂ) (d : n → ℝ) :
    trace (ofEigen W d) = ((∑ i, d i : ℝ) : ℂ) := by
  unfold ofEigen
  rw [trace_mul_comm, ← mul_assoc, show Wᴴ * W = 1 from mem_unitaryGroup_iff'.1 hW, one_mul,
    trace_diagonal, Complex.ofReal_sum]

theorem trace_exp_smul {H : Matrix n n ℂ} (hH : H.IsHermitian) (t : ℝ) :
    trace (NormedSpace.exp ((t : ℂ) • H)) = ((∑ i, Real.exp (t * hH.eigenvalues i) : ℝ) : ℂ) := by
  obtain ⟨W, hW, h⟩ := exists_ofEigen hH
  conv_lhs => rw [h]
  rw [ofEigen_smul, exp_ofEigen hW, trace_ofEigen hW]

theorem ofEigen_diag (W : Matrix n n ℂ) (d : n → ℝ) (i : n) :
    ofEigen W d i i = ((∑ j, ‖W i j‖ ^ 2 * d j : ℝ) : ℂ) := by
  unfold ofEigen
  rw [Matrix.mul_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_diagonal, conjTranspose_apply, RCLike.star_def, mul_right_comm, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_mul]

theorem unitary_row {W : Matrix n n ℂ} (hW : W ∈ unitaryGroup n ℂ) (i : n) :
    ∑ j, ‖W i j‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (mem_unitaryGroup_iff.1 hW) i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  have h2 : ((∑ j, ‖W i j‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← h, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [star_apply, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  exact_mod_cast h2

end Diagonal

section Gibbs

/-- Peierls' inequality for the diagonal entries. -/
theorem peierls {B : Matrix n n ℂ} (hB : B.IsHermitian) :
    ∑ i, Real.exp (B i i).re ≤ (trace (NormedSpace.exp B)).re := by
  obtain ⟨W, hW, h⟩ := exists_ofEigen hB
  rw [h, exp_ofEigen hW, trace, Complex.re_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [diag_apply, ofEigen_diag, ofEigen_diag, Complex.ofReal_re, Complex.ofReal_re]
  set m := ∑ j, ‖W i j‖ ^ 2 * hB.eigenvalues j with hm
  calc Real.exp m = ∑ j, ‖W i j‖ ^ 2 * (Real.exp m * (1 + (hB.eigenvalues j - m))) := by
        have h1 : ∑ j, ‖W i j‖ ^ 2 * (Real.exp m * (1 + (hB.eigenvalues j - m)))
            = Real.exp m * ((1 - m) * ∑ j, ‖W i j‖ ^ 2 + m) := by
          rw [mul_add, hm, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← hm,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [h1, unitary_row hW]
        ring
    _ ≤ ∑ j, ‖W i j‖ ^ 2 * Real.exp (hB.eigenvalues j) := by
        refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have h2 : Real.exp (hB.eigenvalues j)
            = Real.exp m * Real.exp (hB.eigenvalues j - m) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [h2]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        linarith [Real.add_one_le_exp (hB.eigenvalues j - m)]

/-- The Gibbs inequality for finitely many real numbers. -/
theorem gibbs_real [Nonempty n] (k p : n → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    ∑ i, p i * k i - ∑ i, p i * Real.log (p i) ≤ Real.log (∑ i, Real.exp (k i)) := by
  set Z := ∑ i, Real.exp (k i) with hZ
  have hZ0 : 0 < Z := Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  have h1 : ∀ i, p i * k i - p i * Real.log (p i) - p i * Real.log Z
      ≤ Real.exp (k i) / Z - p i := by
    intro i
    rcases (hp i).eq_or_lt with h | h
    · rw [← h]
      simp
      positivity
    · have h2 : Real.log (Real.exp (k i) / (p i * Z)) = k i - Real.log (p i) - Real.log Z := by
        rw [Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp,
          Real.log_mul h.ne' hZ0.ne']
        ring
      have h3 := Real.log_le_sub_one_of_pos (show 0 < Real.exp (k i) / (p i * Z) by positivity)
      rw [h2] at h3
      have h4 := mul_le_mul_of_nonneg_left h3 h.le
      have h5 : p i * (Real.exp (k i) / (p i * Z) - 1) = Real.exp (k i) / Z - p i := by
        field_simp
      linarith
  have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div, hs, ← hZ,
    div_self hZ0.ne'] at h2
  linarith

/-- The Gibbs variational principle for a trial state with eigenvalues `p`. -/
theorem gibbs_ofEigen [Nonempty n] {K V : Matrix n n ℂ} (hK : K.IsHermitian)
    (hV : V ∈ unitaryGroup n ℂ) (p : n → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    (trace (ofEigen V p * K)).re - ∑ i, p i * Real.log (p i)
      ≤ Real.log (trace (NormedSpace.exp K)).re := by
  set B := Vᴴ * K * V with hB
  have hBh : B.IsHermitian := isHermitian_conjTranspose_mul_mul V hK
  have h1 : (trace (ofEigen V p * K)).re = ∑ i, p i * (B i i).re := by
    have h2 : trace (ofEigen V p * K) = trace (diagonal (fun i => (p i : ℂ)) * B) := by
      unfold ofEigen
      rw [mul_assoc, mul_assoc, trace_mul_comm, hB]
      simp only [mul_assoc]
    rw [h2, trace, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => by simp [diagonal_mul]
  have h3 : trace (NormedSpace.exp K) = trace (NormedSpace.exp B) := by
    have h4 := exp_conj' V K (unitary_isUnit hV)
    rw [unitary_inv hV] at h4
    rw [hB, h4, trace_mul_comm, ← mul_assoc, show V * Vᴴ = 1 from mem_unitaryGroup_iff.1 hV,
      one_mul]
  rw [h1, h3]
  refine (gibbs_real (fun i => (B i i).re) p hp hs).trans ?_
  exact Real.log_le_log (Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty)
    (peierls hBh)

/-- The Gibbs variational principle for a density matrix. -/
theorem gibbs_density {K ρ : Matrix n n ℂ} (hK : K.IsHermitian) (hρ : ρ.PosSemidef)
    (htr : trace ρ = 1) :
    (trace (ρ * K)).re - (trace (cfc (fun x : ℝ => x * Real.log x) ρ)).re
      ≤ Real.log (trace (NormedSpace.exp K)).re := by
  have hne : Nonempty n := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp [trace] at htr
  obtain ⟨V, hV, h⟩ := exists_ofEigen hρ.isHermitian
  have hs : ∑ i, hρ.isHermitian.eigenvalues i = 1 := by
    have h1 := trace_ofEigen hV hρ.isHermitian.eigenvalues
    rw [← h, htr] at h1
    exact_mod_cast h1.symm
  have h2 : trace (cfc (fun x : ℝ => x * Real.log x) ρ)
      = ((∑ i, hρ.isHermitian.eigenvalues i * Real.log (hρ.isHermitian.eigenvalues i) : ℝ) :
          ℂ) := by
    rw [hρ.isHermitian.cfc_eq]
    exact trace_ofEigen hρ.isHermitian.eigenvectorUnitary.2 fun i =>
      hρ.isHermitian.eigenvalues i * Real.log (hρ.isHermitian.eigenvalues i)
  have h3 := gibbs_ofEigen hK hV _ hρ.eigenvalues_nonneg hs
  rw [← h] at h3
  rw [h2, Complex.ofReal_re]
  exact h3

end Gibbs

end SignFloor
