/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SignFloor.Special

/-!
# Limits of the cancellation on XY bonds
-/

@[expose] public section

open Matrix

namespace SignFloor

theorem block_eq_zero {M : Matrix (Fin 3) (Fin 3) ℝ} (h1 : flipEqual M = 0)
    (h2 : flipOpposite M = 0) : M 0 0 = 0 ∧ M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = 0 := by
  have e1 := congrArg Complex.re h1
  have e2 := congrArg Complex.im h1
  have e3 := congrArg Complex.re h2
  have e4 := congrArg Complex.im h2
  simp [flipEqual, flipOpposite] at e1 e2 e3 e4
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem xy_entry (O₁ O₂ : Matrix (Fin 3) (Fin 3) ℝ) (a b : Fin 3) :
    (O₁ᵀ * diagonal ![1, 1, 0] * O₂ : Matrix (Fin 3) (Fin 3) ℝ) a b = O₁ 0 a * O₂ 0 b + O₁ 1 a * O₂
        1 b := by
  rw [Matrix.mul_apply]
  simp [Fin.sum_univ_three, mul_diagonal]

/-- One of the first two columns of a rotation does not lie on the third axis. -/
theorem exists_column {O : Matrix (Fin 3) (Fin 3) ℝ} (hO : O ∈ orthogonalGroup (Fin 3) ℝ) :
    ∃ a : Fin 3, (a = 0 ∨ a = 1) ∧ 0 < O 0 a ^ 2 + O 1 a ^ 2 := by
  by_contra h
  push Not at h
  have h0 := h 0 (Or.inl rfl)
  have h1 := h 1 (Or.inr rfl)
  have c00 := congrFun (congrFun ((mem_orthogonalGroup_iff' _ _).1 hO) 0) 0
  have c01 := congrFun (congrFun ((mem_orthogonalGroup_iff' _ _).1 hO) 0) 1
  have c11 := congrFun (congrFun ((mem_orthogonalGroup_iff' _ _).1 hO) 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_three] at c00 c01 c11
  have z1 : O 0 0 = 0 := by nlinarith [sq_nonneg (O 0 0), sq_nonneg (O 1 0)]
  have z2 : O 1 0 = 0 := by nlinarith [sq_nonneg (O 0 0), sq_nonneg (O 1 0)]
  rw [z1, z2] at c00 c01
  have h3 : (O 2 0 * O 2 0) * (O 2 1 * O 2 1) = 0 := by
    have : O 2 0 * O 2 1 = 0 := by linarith
    linear_combination (O 2 0 * O 2 1) * this
  have h4 : O 2 0 * O 2 0 = 1 := by linarith
  rw [h4, one_mul] at h3
  nlinarith [sq_nonneg (O 0 1), sq_nonneg (O 1 1)]

/-- Three nonzero vectors of the plane are not pairwise orthogonal. -/
theorem not_three_orthogonal {a b c d e f : ℝ} (h1 : 0 < a ^ 2 + b ^ 2) (h2 : 0 < c ^ 2 + d ^ 2)
    (h3 : 0 < e ^ 2 + f ^ 2) (o1 : a * c + b * d = 0) (o2 : c * e + d * f = 0)
    (o3 : e * a + f * b = 0) : False := by
  have k1 : (a * d - b * c) ^ 2 = (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
    linear_combination (-(a * c + b * d)) * o1
  have k2 : (a * d - b * c) * e = 0 := by
    linear_combination d * o3 - b * o2
  have k3 : (a * d - b * c) * f = 0 := by
    linear_combination a * o2 - c * o3
  have k4 : (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) * (e ^ 2 + f ^ 2) = 0 := by
    rw [← k1]
    linear_combination (a * d - b * c) * e * k2 + (a * d - b * c) * f * k3
  exact absurd k4 (by positivity)

/-- On a triangle of XY bonds no single-site rotation removes the pair flips of all bonds. -/
theorem xy_triangle (O : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ)
    (hO : ∀ i, O i ∈ orthogonalGroup (Fin 3) ℝ)
    (h : ∀ i j : Fin 3, (i, j) ∈ ({(0, 1), (1, 2), (2, 0)} : Finset (Fin 3 × Fin 3)) →
      flipEqual ((O i)ᵀ * diagonal ![1, 1, 0] * O j) = 0 ∧
      flipOpposite ((O i)ᵀ * diagonal ![1, 1, 0] * O j) = 0) : False := by
  have key : ∀ i j : Fin 3, (i, j) ∈ ({(0, 1), (1, 2), (2, 0)} : Finset (Fin 3 × Fin 3)) →
      ∀ a b : Fin 3, (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) →
        O i 0 a * O j 0 b + O i 1 a * O j 1 b = 0 := by
    intro i j hij a b ha hb
    obtain ⟨z1, z2, z3, z4⟩ := block_eq_zero (h i j hij).1 (h i j hij).2
    rw [xy_entry] at z1 z2 z3 z4
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> assumption
  obtain ⟨a, ha, ha'⟩ := exists_column (hO 0)
  obtain ⟨b, hb, hb'⟩ := exists_column (hO 1)
  obtain ⟨c, hc, hc'⟩ := exists_column (hO 2)
  exact not_three_orthogonal ha' hb' hc' (key 0 1 (by decide) a b ha hb)
    (key 1 2 (by decide) b c hb hc) (key 2 0 (by decide) c a hc ha)

/-- If the pair flips of an XY bond vanish, a flip of a single spin survives. -/
theorem xy_single_flip {O₁ O₂ : Matrix (Fin 3) (Fin 3) ℝ} (h₁ : O₁ ∈ orthogonalGroup (Fin 3) ℝ)
    (h₂ : O₂ ∈ orthogonalGroup (Fin 3) ℝ)
    (h1 : flipEqual (O₁ᵀ * diagonal ![1, 1, 0] * O₂) = 0)
    (h2 : flipOpposite (O₁ᵀ * diagonal ![1, 1, 0] * O₂) = 0) :
    (O₁ᵀ * diagonal ![1, 1, 0] * O₂ : Matrix (Fin 3) (Fin 3) ℝ) 2 0 ≠ 0 ∨
      (O₁ᵀ * diagonal ![1, 1, 0] * O₂ : Matrix (Fin 3) (Fin 3) ℝ) 2 1 ≠ 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨z1, z2, z3, z4⟩ := block_eq_zero h1 h2
  obtain ⟨z5, z6⟩ := hc
  rw [xy_entry] at z1 z2 z3 z4 z5 z6
  obtain ⟨b, hb, hb'⟩ := exists_column h₂
  have key : ∀ a : Fin 3, O₁ 0 a * O₂ 0 b + O₁ 1 a * O₂ 1 b = 0 := by
    intro a
    rcases hb with rfl | rfl <;> fin_cases a <;> assumption
  have r00 := congrFun (congrFun ((mem_orthogonalGroup_iff _ _).1 h₁) 0) 0
  have r01 := congrFun (congrFun ((mem_orthogonalGroup_iff _ _).1 h₁) 0) 1
  have r11 := congrFun (congrFun ((mem_orthogonalGroup_iff _ _).1 h₁) 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_three] at r00 r01 r11
  have k0 := key 0
  have k1 := key 1
  have k2 := key 2
  have e0 : O₂ 0 b = 0 := by
    linear_combination O₁ 0 0 * k0 + O₁ 0 1 * k1 + O₁ 0 2 * k2 - O₂ 0 b * r00 - O₂ 1 b * r01
  have e1 : O₂ 1 b = 0 := by
    linear_combination O₁ 1 0 * k0 + O₁ 1 1 * k1 + O₁ 1 2 * k2 - O₂ 0 b * r01 - O₂ 1 b * r11
  rw [e0, e1] at hb'
  simp at hb'

end SignFloor
