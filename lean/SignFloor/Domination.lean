/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SignFloor.Gibbs

/-!
# Entrywise domination of matrix exponentials
-/

@[expose] public section

open Matrix Filter Topology
open scoped ComplexOrder Nat

namespace SignFloor

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The moduli of the entries of `A` are at most the entries of `B`, which are real. -/
def Dominated (A B : Matrix n n ℂ) : Prop := ∀ a b, ((‖A a b‖ : ℝ) : ℂ) ≤ B a b

omit [Fintype n] in
theorem dominated_one : Dominated (1 : Matrix n n ℂ) 1 := by
  intro a b
  rw [Matrix.one_apply]
  split_ifs <;> simp

omit [DecidableEq n] in
theorem Dominated.mul {A B A' B' : Matrix n n ℂ} (h : Dominated A B) (h' : Dominated A' B') :
    Dominated (A * A') (B * B') := by
  intro a b
  rw [Matrix.mul_apply, Matrix.mul_apply]
  calc ((‖∑ c, A a c * A' c b‖ : ℝ) : ℂ) ≤ ((∑ c, ‖A a c‖ * ‖A' c b‖ : ℝ) : ℂ) := by
        rw [Complex.real_le_real]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => (norm_mul _ _).le)
    _ = ∑ c, ((‖A a c‖ : ℝ) : ℂ) * ((‖A' c b‖ : ℝ) : ℂ) := by push_cast; rfl
    _ ≤ ∑ c, B a c * B' c b := by
        refine Finset.sum_le_sum fun c _ => ?_
        have h0 : (0 : ℂ) ≤ ((‖A' c b‖ : ℝ) : ℂ) := by
          rw [← Complex.ofReal_zero, Complex.real_le_real]
          exact norm_nonneg _
        have h1 : (0 : ℂ) ≤ ((‖A a c‖ : ℝ) : ℂ) := by
          rw [← Complex.ofReal_zero, Complex.real_le_real]
          exact norm_nonneg _
        exact mul_le_mul (h a c) (h' c b) h0 (h1.trans (h a c))

theorem Dominated.pow {A B : Matrix n n ℂ} (h : Dominated A B) (k : ℕ) :
    Dominated (A ^ k) (B ^ k) := by
  induction k with
  | zero => simpa using dominated_one
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem hasSum_exp_apply (A : Matrix n n ℂ) (a b : n) :
    HasSum (fun k : ℕ => ((k ! : ℂ)⁻¹) * (A ^ k) a b) (NormedSpace.exp A a b) := by
  letI : NormedRing (Matrix n n ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℂ (Matrix n n ℂ) := Matrix.linftyOpNormedAlgebra
  have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A
  exact Pi.hasSum.1 (Pi.hasSum.1 h a) b

theorem Dominated.exp {A B : Matrix n n ℂ} (h : Dominated A B) :
    Dominated (NormedSpace.exp A) (NormedSpace.exp B) := by
  intro a b
  have hA := (hasSum_exp_apply A a b).tendsto_sum_nat
  have hB := (hasSum_exp_apply B a b).tendsto_sum_nat
  have hA' : Tendsto (fun N => ((‖∑ k ∈ Finset.range N, ((k ! : ℂ)⁻¹) * (A ^ k) a b‖ : ℝ) : ℂ))
      atTop (𝓝 ((‖NormedSpace.exp A a b‖ : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp hA.norm
  refine le_of_tendsto_of_tendsto' hA' hB fun N => ?_
  calc ((‖∑ k ∈ Finset.range N, ((k ! : ℂ)⁻¹) * (A ^ k) a b‖ : ℝ) : ℂ)
      ≤ ((∑ k ∈ Finset.range N, ((k ! : ℝ)⁻¹) * ‖(A ^ k) a b‖ : ℝ) : ℂ) := by
        rw [Complex.real_le_real]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [norm_mul, norm_inv, Complex.norm_natCast]
    _ = ∑ k ∈ Finset.range N, ((k ! : ℂ)⁻¹) * ((‖(A ^ k) a b‖ : ℝ) : ℂ) := by push_cast; rfl
    _ ≤ _ := by
        refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h.pow k a b) ?_
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_zero,
          Complex.real_le_real]
        positivity

theorem exp_smul_one_add (c : ℂ) (A : Matrix n n ℂ) :
    NormedSpace.exp (c • (1 : Matrix n n ℂ) + A) = Complex.exp c • NormedSpace.exp A := by
  rw [exp_add_of_commute _ _ ((Commute.one_left A).smul_left c)]
  have h : c • (1 : Matrix n n ℂ) = diagonal fun _ => c := by
    ext a b
    by_cases h : a = b <;> simp [h]
  rw [h, exp_diagonal]
  have h2 : (diagonal (NormedSpace.exp fun _ : n => c) : Matrix n n ℂ) = Complex.exp c • 1 := by
    ext a b
    by_cases h : a = b <;> simp [h, Pi.coe_exp, Complex.exp_eq_exp_ℂ]
  rw [h2, smul_mul_assoc, one_mul]

/-- The partition function of the comparison matrix is at least the original one. -/
theorem trace_exp_le_comparison {H : Matrix n n ℂ} (hH : H.IsHermitian) {β : ℝ} (hβ : 0 ≤ β) :
    (trace (NormedSpace.exp (-(β : ℂ) • H))).re
      ≤ (trace (NormedSpace.exp (-(β : ℂ) • comparison H))).re := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ a, (H a a).re ≤ c := by
    obtain ⟨c, hc⟩ := (Set.finite_range fun a => (H a a).re).bddAbove
    exact ⟨c, fun a => hc ⟨a, rfl⟩⟩
  have hdiag : ∀ a, H a a = ((H a a).re : ℂ) := fun a =>
      (Complex.conj_eq_iff_re.1 (hH.apply a a)).symm
  have hD : Dominated (((β * c : ℝ) : ℂ) • (1 : Matrix n n ℂ) + -(β : ℂ) • H)
      (((β * c : ℝ) : ℂ) • (1 : Matrix n n ℂ) + -(β : ℂ) • comparison H) := by
    intro a b
    by_cases h : a = b
    · subst h
      have h1 : (((β * c : ℝ) : ℂ) • (1 : Matrix n n ℂ) + -(β : ℂ) • H) a a
          = ((β * (c - (H a a).re) : ℝ) : ℂ) := by
        rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, hdiag a]
        simp
        ring
      have h2 : (((β * c : ℝ) : ℂ) • (1 : Matrix n n ℂ) + -(β : ℂ) • comparison H) a a
          = ((β * (c - (H a a).re) : ℝ) : ℂ) := by
        rw [← h1]
        simp [comparison]
      rw [h1, h2, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hβ (sub_nonneg.2 (hc a)))]
    · refine le_of_eq ?_
      simp [comparison, h, abs_of_nonneg hβ]
  have hE := hD.exp
  rw [exp_smul_one_add, exp_smul_one_add] at hE
  have hs : (trace (Complex.exp ((β * c : ℝ) : ℂ) • NormedSpace.exp (-(β : ℂ) • H))).re
      ≤ (trace (Complex.exp ((β * c : ℝ) : ℂ) •
        NormedSpace.exp (-(β : ℂ) • comparison H))).re := by
    unfold trace
    rw [Complex.re_sum, Complex.re_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    refine (Complex.re_le_norm _).trans ?_
    exact (Complex.le_def.1 (hE a a)).1
  rw [trace_smul, trace_smul, ← Complex.ofReal_exp, smul_eq_mul, smul_eq_mul,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul] at hs
  exact le_of_mul_le_mul_left hs (Real.exp_pos _)

end SignFloor
