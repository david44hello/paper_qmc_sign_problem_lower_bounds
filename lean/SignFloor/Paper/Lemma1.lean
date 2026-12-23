/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SignFloor.Ceiling
public import SignFloor.Domination

/-!
# Lemma 1: the variational comparison
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace SignFloor

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem trace_exp_rotated {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) (H : Matrix n n ℂ)
    (c : ℂ) : trace (NormedSpace.exp (c • rotated U H)) = trace (NormedSpace.exp (c • H)) := by
  have h : c • rotated U H = U⁻¹ * (c • H) * U := by
    rw [unitary_inv hU]
    simp [rotated]
  rw [h, exp_conj' _ _ (unitary_isUnit hU), trace_mul_comm, ← mul_assoc, unitary_inv hU,
    show U * Uᴴ = 1 from mem_unitaryGroup_iff.1 hU, one_mul]

theorem freeEnergy_rotated (N : ℕ) (β : ℝ) {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ)
    (H : Matrix n n ℂ) : freeEnergy N β (rotated U H) = freeEnergy N β H := by
  unfold freeEnergy
  rw [trace_exp_rotated hU]

theorem minEigenvalue_rotated {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) (H : Matrix n n ℂ) :
    minEigenvalue (rotated U H) = minEigenvalue H := by
  unfold minEigenvalue
  congr 1
  exact Unitary.spectrum_star_left_conjugate (U := ⟨U, hU⟩)

/-- The least eigenvalue is attained by a unit vector. -/
theorem exists_ground [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    ∃ i, minEigenvalue H = hH.eigenvalues i ∧ ∀ j, hH.eigenvalues i ≤ hH.eigenvalues j := by
  obtain ⟨i, hi⟩ := Finite.exists_min hH.eigenvalues
  refine ⟨i, ?_, hi⟩
  unfold minEigenvalue
  rw [hH.spectrum_real_eq_range_eigenvalues]
  exact (IsLeast.csInf_eq ⟨⟨i, rfl⟩, by rintro _ ⟨j, rfl⟩; exact hi j⟩)

theorem exists_ground_vector [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    ∃ φ : n → ℂ, ∑ a, ‖φ a‖ ^ 2 = 1 ∧ (star φ ⬝ᵥ H *ᵥ φ).re = minEigenvalue H := by
  obtain ⟨i, hi, -⟩ := exists_ground hH
  refine ⟨hH.eigenvectorBasis i, ?_, ?_⟩
  · have h := EuclideanSpace.norm_sq_eq (hH.eigenvectorBasis i)
    rw [hH.eigenvectorBasis.norm_eq_one, one_pow] at h
    exact h.symm
  · rw [hi, hH.eigenvalues_eq]
    rfl

/-- The quadratic form of the comparison matrix at a nonnegative vector. -/
theorem comparison_form (H : Matrix n n ℂ) (φ : n → ℝ) :
    (star (fun a => (φ a : ℂ)) ⬝ᵥ comparison H *ᵥ fun a => (φ a : ℂ)).re
      = ∑ a, φ a ^ 2 * (H a a).re
        - ∑ a, ∑ b ∈ Finset.univ.erase a, φ a * φ b * ‖H a b‖ := by
  rw [← Finset.sum_sub_distrib, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mulVec, dotProduct, Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
    Complex.add_re, sub_eq_add_neg, ← Finset.sum_neg_distrib, Complex.re_sum]
  congr 1
  · simp [comparison]
    ring
  · refine Finset.sum_congr rfl fun b hb => ?_
    simp [comparison, (Finset.ne_of_mem_erase hb).symm]
    ring

theorem comparison_form_abs_le {H : Matrix n n ℂ} (ψ : n → ℂ) :
    (star (fun a => (‖ψ a‖ : ℂ)) ⬝ᵥ comparison H *ᵥ fun a => (‖ψ a‖ : ℂ)).re
      ≤ (star ψ ⬝ᵥ H *ᵥ ψ).re := by
  rw [comparison_form H fun a => ‖ψ a‖, ← Finset.sum_sub_distrib, dotProduct, Complex.re_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [mulVec, dotProduct, Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
    Complex.add_re, sub_eq_add_neg, ← Finset.sum_neg_distrib, Complex.re_sum]
  refine add_le_add (le_of_eq ?_) (Finset.sum_le_sum fun b _ => ?_)
  · have h : star (ψ a) * (H a a * ψ a) = ((‖ψ a‖ ^ 2 : ℝ) : ℂ) * H a a := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, RCLike.star_def]
      ring
    rw [Pi.star_apply, h, Complex.re_ofReal_mul]
  · have h := Complex.abs_re_le_norm (star ψ a * (H a b * ψ b))
    rw [norm_mul, norm_mul, Pi.star_apply, norm_star] at h
    have h2 := (abs_le.1 h).1
    calc _ = -(‖ψ a‖ * (‖H a b‖ * ‖ψ b‖)) := by ring
      _ ≤ _ := h2

theorem minEigenvalue_comparison_le_self {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    minEigenvalue (comparison H) ≤ minEigenvalue H := by
  rcases isEmpty_or_nonempty n with h | h
  · have : comparison H = H := by
      ext a
      exact h.elim a
    rw [this]
  · obtain ⟨φ, h1, h2⟩ := exists_ground_vector hH
    have h3 := minEigenvalue_le (comparison_isHermitian hH) fun a => (‖φ a‖ : ℂ)
    have h4 : ∑ a, ‖((‖φ a‖ : ℝ) : ℂ)‖ ^ 2 = 1 := by
      rw [← h1]
      exact Finset.sum_congr rfl fun a _ => by rw [Complex.norm_real, norm_norm]
    rw [h4, mul_one] at h3
    exact h3.trans ((comparison_form_abs_le φ).trans h2.le)

theorem trace_exp_pos [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) (t : ℝ) :
    0 < (trace (NormedSpace.exp ((t : ℂ) • H))).re := by
  rw [trace_exp_smul hH, Complex.ofReal_re]
  exact Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty

theorem freeEnergy_comparison_le (N : ℕ) {H : Matrix n n ℂ} (hH : H.IsHermitian) {β : ℝ}
    (hβ : 0 ≤ β) : freeEnergy N β (comparison H) ≤ freeEnergy N β H := by
  rcases isEmpty_or_nonempty n with h | h
  · have : comparison H = H := by
      ext a
      exact h.elim a
    rw [this]
  · unfold freeEnergy
    have h1 := trace_exp_le_comparison hH hβ
    have h2 := trace_exp_pos hH (-β)
    rw [Complex.ofReal_neg] at h2
    exact div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log h2 h1)) (by positivity)

/-- The inequalities of Lemma 1 (i) without conditions on `N` and on the number of basis states.
Outside the domain of the physical quantities this is only an algebraic
statement. -/
theorem lemma_1_i_general {H : Matrix n n ℂ} (hH : H.IsHermitian) {U : Matrix n n ℂ}
    (hU : U ∈ unitaryGroup n ℂ) (N : ℕ) :
    (∀ ψ : n → ℂ, (star (fun a => (‖ψ a‖ : ℂ)) ⬝ᵥ
        comparison (rotated U H) *ᵥ fun a => (‖ψ a‖ : ℂ)).re
      ≤ (star ψ ⬝ᵥ rotated U H *ᵥ ψ).re) ∧
    minEigenvalue (comparison (rotated U H)) / N ≤ minEigenvalue H / N ∧
    0 ≤ groundCost N H U ∧
    ∀ β : ℝ, 0 < β →
      (trace (NormedSpace.exp (-(β : ℂ) • H))).re
        ≤ (trace (NormedSpace.exp (-(β : ℂ) • comparison (rotated U H)))).re ∧
      0 ≤ cost N β H U := by
  have hR := rotated_isHermitian U hH
  have h1 := minEigenvalue_comparison_le_self hR
  rw [minEigenvalue_rotated hU] at h1
  have h2 : minEigenvalue (comparison (rotated U H)) / N ≤ minEigenvalue H / N :=
    div_le_div_of_nonneg_right h1 (Nat.cast_nonneg N)
  refine ⟨comparison_form_abs_le, h2, sub_nonneg.2 h2, fun β hβ => ⟨?_, ?_⟩⟩
  · rw [← trace_exp_rotated hU]
    exact trace_exp_le_comparison hR hβ.le
  · have h3 := freeEnergy_comparison_le N hR hβ.le
    rw [freeEnergy_rotated N β hU] at h3
    exact sub_nonneg.2 h3

set_option linter.unusedVariables false in -- the conditions name the domain, the proof does not need all of them
/-- **Lemma 1 (i).** For a Hermitian matrix `H` with at least one basis state, `N ≥ 1` sites and a
unitary `U`, the comparison matrix has the smaller quadratic form at the vector of moduli, the
smaller ground energy and, for `β > 0`, the larger partition function. So the comparison costs are
nonnegative. -/
theorem lemma_1_i [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) {U : Matrix n n ℂ}
    (hU : U ∈ unitaryGroup n ℂ) {N : ℕ} (hN : 1 ≤ N) :
    (∀ ψ : n → ℂ, (star (fun a => (‖ψ a‖ : ℂ)) ⬝ᵥ
        comparison (rotated U H) *ᵥ fun a => (‖ψ a‖ : ℂ)).re
      ≤ (star ψ ⬝ᵥ rotated U H *ᵥ ψ).re) ∧
    minEigenvalue (comparison (rotated U H)) / N ≤ minEigenvalue H / N ∧
    0 ≤ groundCost N H U ∧
    ∀ β : ℝ, 0 < β →
      (trace (NormedSpace.exp (-(β : ℂ) • H))).re
        ≤ (trace (NormedSpace.exp (-(β : ℂ) • comparison (rotated U H)))).re ∧
      0 ≤ cost N β H U :=
  lemma_1_i_general hH hU N

/-- **Lemma 1 (ii).** The ceiling from a nonnegative unit vector and a set of off-diagonal pairs, for
`N ≥ 1` sites. -/
theorem lemma_1_ii {H : Matrix n n ℂ} (hH : H.IsHermitian) (U : Matrix n n ℂ) {N : ℕ} (hN : 1 ≤ N)
    (φ : n → ℝ) (h0 : ∀ a, 0 ≤ φ a) (h1 : ∑ a, φ a ^ 2 = 1) (S : Finset (n × n))
    (hS : ∀ p ∈ S, p.1 ≠ p.2) :
    minEigenvalue (comparison (rotated U H)) / N
      ≤ 1 / N * ∑ a, φ a ^ 2 * (rotated U H a a).re
        - 1 / N * ∑ p ∈ S, φ p.1 * φ p.2 * ‖rotated U H p.1 p.2‖ := by
  have hR := rotated_isHermitian U hH
  have h2 := minEigenvalue_le (comparison_isHermitian hR) fun a => (φ a : ℂ)
  have h3 : ∑ a, ‖(φ a : ℂ)‖ ^ 2 = 1 := by
    rw [← h1]
    exact Finset.sum_congr rfl fun a _ => by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [h3, mul_one, comparison_form] at h2
  have h4 : ∑ p ∈ S, φ p.1 * φ p.2 * ‖rotated U H p.1 p.2‖
      ≤ ∑ a, ∑ b ∈ Finset.univ.erase a, φ a * φ b * ‖rotated U H a b‖ := by
    rw [Finset.sum_sigma']
    rw [← Finset.sum_image (s := S) (g := fun p : n × n => (⟨p.1, p.2⟩ : Σ _ : n, n))
      (f := fun x : Σ _ : n, n => φ x.1 * φ x.2 * ‖rotated U H x.1 x.2‖)
      (fun p _ q _ h => by
        cases p
        cases q
        simpa using h)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ =>
      mul_nonneg (mul_nonneg (h0 _) (h0 _)) (norm_nonneg _)
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    simp [(hS p hp).symm]
  rw [← mul_sub, div_eq_mul_one_div, mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) (one_div_pos.2 (Nat.cast_pos.2 hN)).le

/-- **Lemma 1 (iii).** The Peierls--Bogoliubov ceiling at inverse temperature `β` from a density
matrix `ρ`, for `N ≥ 1` sites. Here `ρ ln ρ` is the function `x ln x` of `ρ`, with value `0` at `x = 0`. -/
theorem lemma_1_iii {H : Matrix n n ℂ} (hH : H.IsHermitian) (U : Matrix n n ℂ) {N : ℕ}
    (hN : 1 ≤ N) {β : ℝ} (hβ : 0 < β) {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (htr : trace ρ = 1) :
    freeEnergy N β (comparison (rotated U H))
      ≤ 1 / N * (trace (ρ * comparison (rotated U H))).re
        + 1 / (β * N) * (trace (cfc (fun x : ℝ => x * Real.log x) ρ)).re := by
  set A := comparison (rotated U H) with hA
  have hAh : A.IsHermitian := comparison_isHermitian (rotated_isHermitian U hH)
  have hK : (-(β : ℂ) • A).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_smul, hAh.eq]
    simp
  have h := gibbs_density hK hρ htr
  rw [mul_smul_comm, trace_smul, smul_eq_mul, ← Complex.ofReal_neg, Complex.re_ofReal_mul,
    Complex.ofReal_neg] at h
  unfold freeEnergy
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  rw [div_le_iff₀ (by positivity)]
  have h2 : (1 / N * (trace (ρ * A)).re
      + 1 / (β * N) * (trace (cfc (fun x : ℝ => x * Real.log x) ρ)).re) * (β * N)
      = β * (trace (ρ * A)).re + (trace (cfc (fun x : ℝ => x * Real.log x) ρ)).re := by
    field_simp
  rw [h2]
  linarith

end SignFloor
