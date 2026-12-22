/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SignFloor.Cluster.Values
public import SignFloor.Paper.Theorem6

/-!
# The operator norm of a real combination of products of Pauli matrices
-/

@[expose] public section

open Matrix
open scoped Kronecker

namespace SignFloor

section General

variable {m : Type*} [Fintype m] [DecidableEq m]

theorem opNorm_unitary_le {W : Matrix m m ℂ} (hW : W ∈ unitaryGroup m ℂ) : opNorm W ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
  rw [one_mul]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact (unitary_norm hW (WithLp.ofLp w)).le

theorem opNorm_sum_le {ι : Type*} (s : Finset ι) (d : ι → ℝ) (X : ι → Matrix m m ℂ)
    (hX : ∀ k, X k ∈ unitaryGroup m ℂ) : opNorm (∑ k ∈ s, (d k : ℂ) • X k) ≤ ∑ k ∈ s, |d k| := by
  unfold opNorm
  rw [map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (opNorm_unitary_le (hX k))

theorem norm_le_opNorm_of_eigenvector {X : Matrix m m ℂ} {v : m → ℂ} (hv : v ≠ 0) {c : ℂ}
    (h : X *ᵥ v = c • v) : ‖c‖ ≤ opNorm X := by
  let w : EuclideanSpace ℂ m := WithLp.toLp 2 v
  have hw : 0 < ‖w‖ := norm_pos_iff.2 fun h0 => hv (congrArg WithLp.ofLp h0)
  have h1 := (toEuclideanCLM (n := m) (𝕜 := ℂ) X).le_opNorm w
  have h2 : toEuclideanCLM (n := m) (𝕜 := ℂ) X w = c • w := by
    apply (WithLp.ofLp_injective 2)
    exact h
  rw [h2, norm_smul] at h1
  exact le_of_mul_le_mul_right h1 hw

/-- Three commuting involutions with product `-1` and trace zero have common eigenvectors for every
admissible choice of signs. -/
theorem exists_common_eigenvector [Nonempty m] {X Y Z : Matrix m m ℂ} (hX : X * X = 1)
    (hY : Y * Y = 1) (hXY : X * Y = -Z) (hYX : Y * X = -Z) (tX : trace X = 0) (tY : trace Y = 0)
    (tZ : trace Z = 0) {s t : ℂ} (hs : s * s = 1) (ht : t * t = 1) :
    ∃ v : m → ℂ, v ≠ 0 ∧ X *ᵥ v = s • v ∧ Y *ᵥ v = t • v ∧ Z *ᵥ v = (-(s * t)) • v := by
  let E : Matrix m m ℂ := 1 + s • X + t • Y - (s * t) • Z
  have hXZ : X * Z = -Y := by
    have h : Z = -(X * Y) := by rw [hXY, neg_neg]
    rw [h, mul_neg, ← mul_assoc, hX, one_mul]
  have hYZ : Y * Z = -X := by
    have h : Z = -(Y * X) := by rw [hYX, neg_neg]
    rw [h, mul_neg, ← mul_assoc, hY, one_mul]
  have eX : X * E = s • E := by
    simp only [E, mul_sub, mul_add, mul_one, mul_smul_comm, hX, hXY, hXZ, smul_sub, smul_add,
      smul_smul, ← mul_assoc, hs, one_mul, one_smul]
    module
  have eY : Y * E = t • E := by
    have h : t * (s * t) = s := by rw [mul_left_comm, ht, mul_one]
    simp only [E, mul_sub, mul_add, mul_one, mul_smul_comm, hY, hYX, hYZ, smul_sub, smul_add,
      smul_smul, h, ht, one_smul]
    module
  have eZ : Z * E = (-(s * t)) • E := by
    have h : Z = -(X * Y) := by rw [hXY, neg_neg]
    conv_lhs => rw [h, neg_mul, mul_assoc, eY, mul_smul_comm, eX, smul_smul]
    rw [neg_smul, mul_comm]
  have tE : trace E ≠ 0 := by
    simp only [E, trace_sub, trace_add, trace_smul, tX, tY, tZ, trace_one, smul_zero, add_zero,
      sub_zero]
    exact Nat.cast_ne_zero.2 Fintype.card_ne_zero
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero tE
  refine ⟨fun k => E k i, fun h => hi (congrFun h i), ?_, ?_, ?_⟩
  · funext k
    exact congrFun (congrFun eX k) i
  · funext k
    exact congrFun (congrFun eY k) i
  · funext k
    exact congrFun (congrFun eZ k) i

end General

section Combination

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- The rotated spin component `x · σ̃_a` along a real vector `x`. -/
noncomputable def siteCombination (U : Op A) (a : A) (x : Fin 3 → ℝ) : Op A :=
  ∑ μ, (x μ : ℂ) • rotatedPauli U a μ

theorem siteCombination_mul {U : Op A} (hU : U ∈ unitaryGroup (Config A) ℂ) (a : A)
    (x y : Fin 3 → ℝ) : siteCombination U a x * siteCombination U a y
      = ((x ⬝ᵥ y : ℝ) : ℂ) • 1 + Complex.I • siteCombination U a
        ![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0] := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6⟩ := rotatedPauli_table hU a
  unfold siteCombination
  simp only [dotProduct, Fin.sum_univ_three, add_mul, mul_add, smul_mul_smul_comm, a0, a1, a2, a3,
    a4, a5, a6, cons_val_zero, cons_val_one, cons_val]
  push_cast
  module

theorem trace_siteCombination {U : Op A} (hU : U ∈ unitaryGroup (Config A) ℂ) (a : A)
    (x : Fin 3 → ℝ) : trace (siteCombination U a x) = 0 := by
  unfold siteCombination
  simp only [trace_sum, trace_smul, trace_rotatedPauli hU, smul_zero, Finset.sum_const_zero]

theorem siteCombination_neg (U : Op A) (a : A) (x : Fin 3 → ℝ) :
    siteCombination U a (-x) = -siteCombination U a x := by
  unfold siteCombination
  simp [Finset.sum_neg_distrib]

/-- The first two columns of a rotation matrix are orthonormal and their cross product is the third
column. -/
theorem rotation_columns {P : Matrix (Fin 3) (Fin 3) ℝ}
    (hP : P ∈ specialOrthogonalGroup (Fin 3) ℝ) :
    (∀ k l, (fun μ => P μ k) ⬝ᵥ (fun μ => P μ l) = if k = l then 1 else 0) ∧
    ![P 1 0 * P 2 1 - P 2 0 * P 1 1, P 2 0 * P 0 1 - P 0 0 * P 2 1, P 0 0 * P 1 1 - P 1 0 * P 0 1]
      = fun μ => P μ 2 := by
  obtain ⟨h1, h2⟩ := mem_specialOrthogonalGroup_iff.1 hP
  constructor
  · intro k l
    have h := congrFun (congrFun ((mem_orthogonalGroup_iff' _ _).1 h1) k) l
    rwa [Matrix.mul_apply, Matrix.one_apply] at h
  · have h3 : adjugate P = Pᵀ := by
      calc adjugate P = adjugate P * (P * Pᵀ) := by
            rw [show P * Pᵀ = 1 from (mem_orthogonalGroup_iff _ _).1 h1, mul_one]
        _ = Pᵀ := by rw [← mul_assoc, adjugate_mul, h2, one_smul, one_mul]
    rw [adjugate_fin_three] at h3
    have e0 := congrFun (congrFun h3 2) 0
    have e1 := congrFun (congrFun h3 2) 1
    have e2 := congrFun (congrFun h3 2) 2
    simp at e0 e1 e2
    funext μ
    fin_cases μ
    · simp
      linarith
    · simp
      linarith
    · simp
      linarith

end Combination

section Witness

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- The operator norm of the Pauli witness of a real matrix is the sum of the singular values of
that matrix. -/
theorem opNorm_pauliWitness {UA : Op A} {UB : Op B} (hA : UA ∈ unitaryGroup (Config A) ℂ)
    (hB : UB ∈ unitaryGroup (Config B) ℂ) (a : A) (b : B) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    opNorm (pauliWitness UA UB a b M)
      = singularValue M 0 + singularValue M 1 + singularValue M 2 := by
  obtain ⟨P, hP, Q, hQ, ε, hε, hM⟩ := exists_svd_rotation M
  obtain ⟨hP1, hP2⟩ := rotation_columns hP
  obtain ⟨hQ1, hQ2⟩ := rotation_columns hQ
  have s0 := singularValue_nonneg M 0
  have s1 := singularValue_nonneg M 1
  have s2 := singularValue_nonneg M 2
  let p : Fin 3 → Fin 3 → ℝ := fun k μ => P μ k
  let q : Fin 3 → Fin 3 → ℝ := fun k μ => Q μ k
  let D : Fin 3 → ℝ := ![singularValue M 0, singularValue M 1, ε * singularValue M 2]
  let X : Fin 3 → Matrix (Config A × Config B) (Config A × Config B) ℂ := fun k =>
    siteCombination UA a (p k) ⊗ₖ siteCombination UB b (q k)
  have hXv : ∀ k, X k = pauliWitness UA UB a b (vecMulVec (p k) (q k)) := fun k =>
    (pauliWitness_vecMulVec UA UB a b (p k) (q k)).symm
  have hW : pauliWitness UA UB a b M = ∑ k, (D k : ℂ) • X k := by
    simp only [hXv]
    unfold pauliWitness
    simp only [Finset.smul_sum, smul_smul]
    symm
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun μ _ => ?_)
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun ν _ => ?_)
    rw [← Finset.sum_smul]
    congr 1
    have h : M μ ν = ∑ k, D k * vecMulVec (p k) (q k) μ ν := by
      conv_lhs => rw [hM]
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_diagonal, transpose_apply, vecMulVec_apply]
      simp only [D, p, q]
      ring
    rw [h]
    push_cast
    rfl
  have hu : ∀ k, X k ∈ unitaryGroup (Config A × Config B) ℂ := by
    intro k
    rw [hXv]
    refine pauliWitness_unitary hA hB a b ?_ ?_
    · have h := hP1 k k
      simp only [dotProduct, ite_true] at h
      simpa [p, sq] using h
    · have h := hQ1 k k
      simp only [dotProduct, ite_true] at h
      simpa [q, sq] using h
  have hsq : ∀ k, X k * X k = 1 := by
    intro k
    have h1 := siteCombination_mul hA a (p k) (p k)
    have h2 := siteCombination_mul hB b (q k) (q k)
    have z : ∀ x : Fin 3 → ℝ, (![x 1 * x 2 - x 2 * x 1, x 2 * x 0 - x 0 * x 2,
        x 0 * x 1 - x 1 * x 0] : Fin 3 → ℝ) = 0 := by
      intro x
      funext μ
      fin_cases μ <;> simp <;> ring
    rw [z, show p k ⬝ᵥ p k = 1 by simpa using hP1 k k] at h1
    rw [z, show q k ⬝ᵥ q k = 1 by simpa using hQ1 k k] at h2
    simp only [siteCombination, Pi.zero_apply, Complex.ofReal_zero, zero_smul,
      Finset.sum_const_zero, smul_zero, add_zero, Complex.ofReal_one, one_smul] at h1 h2
    simp only [X, siteCombination]
    rw [← mul_kronecker_mul, h1, h2, one_kronecker_one]
  have h01 : X 0 * X 1 = -X 2 := by
    have h1 := siteCombination_mul hA a (p 0) (p 1)
    have h2 := siteCombination_mul hB b (q 0) (q 1)
    rw [show p 0 ⬝ᵥ p 1 = 0 by simpa using hP1 0 1, Complex.ofReal_zero, zero_smul, zero_add,
      hP2] at h1
    rw [show q 0 ⬝ᵥ q 1 = 0 by simpa using hQ1 0 1, Complex.ofReal_zero, zero_smul, zero_add,
      hQ2] at h2
    simp only [X]
    rw [← mul_kronecker_mul, h1, h2, smul_kronecker, kronecker_smul, smul_smul, Complex.I_mul_I,
      neg_smul, one_smul]
  have h10 : X 1 * X 0 = -X 2 := by
    have h1 := siteCombination_mul hA a (p 1) (p 0)
    have h2 := siteCombination_mul hB b (q 1) (q 0)
    have n : ∀ x y : Fin 3 → ℝ, (![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2,
        x 0 * y 1 - x 1 * y 0] : Fin 3 → ℝ) = -![y 1 * x 2 - y 2 * x 1, y 2 * x 0 - y 0 * x 2,
        y 0 * x 1 - y 1 * x 0] := by
      intro x y
      funext μ
      fin_cases μ <;> simp <;> ring
    rw [show p 1 ⬝ᵥ p 0 = 0 by simpa using hP1 1 0, Complex.ofReal_zero, zero_smul, zero_add,
      n, hP2, siteCombination_neg] at h1
    rw [show q 1 ⬝ᵥ q 0 = 0 by simpa using hQ1 1 0, Complex.ofReal_zero, zero_smul, zero_add,
      n, hQ2, siteCombination_neg] at h2
    simp only [X]
    rw [← mul_kronecker_mul, h1, h2, smul_neg, smul_neg, ← neg_smul, ← neg_smul, smul_kronecker,
      kronecker_smul, smul_smul, neg_mul_neg, Complex.I_mul_I, neg_smul, one_smul]
  have ht : ∀ k, trace (X k) = 0 := fun k => by
    simp only [X, trace_kronecker, trace_siteCombination hA, zero_mul]
  apply le_antisymm
  · rw [hW]
    refine (opNorm_sum_le _ D X hu).trans (le_of_eq ?_)
    rw [Fin.sum_univ_three]
    have hε1 : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
    simp only [D, cons_val_zero, cons_val_one, cons_val, abs_mul, hε1, one_mul, abs_of_nonneg s0,
      abs_of_nonneg s1, abs_of_nonneg s2]
  · have key : ∀ s : ℂ, s * s = 1 → (∃ c : ℂ, ‖c‖ = singularValue M 0 + singularValue M 1
        + singularValue M 2 ∧ c = D 0 * s + D 1 * s + D 2 * (-(s * s))) →
        singularValue M 0 + singularValue M 1 + singularValue M 2
          ≤ opNorm (pauliWitness UA UB a b M) := by
      rintro s hs ⟨c, hc, hcD⟩
      obtain ⟨v, hv, e0, e1, e2⟩ := exists_common_eigenvector (hsq 0) (hsq 1) h01 h10 (ht 0)
        (ht 1) (ht 2) hs hs
      rw [← hc]
      refine norm_le_opNorm_of_eigenvector hv ?_
      rw [hW, Fin.sum_univ_three, add_mulVec, add_mulVec, smul_mulVec, smul_mulVec, smul_mulVec,
        e0, e1, e2, hcD]
      module
    have hn : ‖((singularValue M 0 + singularValue M 1 + singularValue M 2 : ℝ) : ℂ)‖
        = singularValue M 0 + singularValue M 1 + singularValue M 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rcases hε with rfl | rfl
    · refine key (-1) (by norm_num) ⟨_, (norm_neg _).trans hn, ?_⟩
      simp [D]
      ring
    · refine key 1 (by norm_num) ⟨_, hn, ?_⟩
      simp [D]

end Witness

end SignFloor
