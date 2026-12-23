/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SignFloor.Paper.Lemma1
public import SignFloor.Rotation

/-!
# Diagonal blocks of a matrix and monomial changes of the basis
-/

@[expose] public section

open Matrix
open scoped Nat

namespace SignFloor

variable {n : Type*} [Fintype n] [DecidableEq n]

section Block

variable {P : n → Prop} [DecidablePred P]

omit [DecidableEq n] in
theorem restrict_mul_left {A B : Matrix n n ℂ} (hA : ∀ s r, A s r ≠ 0 → P s → P r) :
    restrict P (A * B) = restrict P A * restrict P B := by
  ext s t
  unfold restrict
  rw [submatrix_apply, Matrix.mul_apply, Matrix.mul_apply,
    ← Fintype.sum_subtype_add_sum_subtype P fun r => A s.1 r * B r t.1]
  simp only [submatrix_apply]
  rw [add_eq_left]
  refine Finset.sum_eq_zero fun r _ => ?_
  have h : A s.1 r.1 = 0 := by
    by_contra h
    exact r.2 (hA _ _ h s.2)
  rw [h, zero_mul]

omit [DecidableEq n] in
theorem restrict_mul_right {A B : Matrix n n ℂ} (hB : ∀ r t, B r t ≠ 0 → P t → P r) :
    restrict P (A * B) = restrict P A * restrict P B := by
  ext s t
  unfold restrict
  rw [submatrix_apply, Matrix.mul_apply, Matrix.mul_apply,
    ← Fintype.sum_subtype_add_sum_subtype P fun r => A s.1 r * B r t.1]
  simp only [submatrix_apply]
  rw [add_eq_left]
  refine Finset.sum_eq_zero fun r _ => ?_
  have h : B r.1 t.1 = 0 := by
    by_contra h
    exact r.2 (hB _ _ h t.2)
  rw [h, mul_zero]

omit [Fintype n] [DecidableEq n] [DecidablePred P] in
theorem restrict_conjTranspose (A : Matrix n n ℂ) : restrict P Aᴴ = (restrict P A)ᴴ := rfl

omit [Fintype n] [DecidablePred P] in
theorem restrict_one : restrict P (1 : Matrix n n ℂ) = 1 := by
  unfold restrict
  exact submatrix_one _ Subtype.val_injective

omit [Fintype n] [DecidableEq n] [DecidablePred P] in
theorem restrict_isHermitian {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (restrict P A).IsHermitian := hA.submatrix _

omit [Fintype n] [DecidablePred P] in
theorem restrict_comparison (A : Matrix n n ℂ) :
    restrict P (comparison A) = comparison (restrict P A) := by
  ext s t
  change (if s.1 = t.1 then A s.1 s.1 else -(‖A s.1 t.1‖ : ℂ))
    = if s = t then A s.1 s.1 else -(‖A s.1 t.1‖ : ℂ)
  simp only [Subtype.ext_iff]

/-- A unitary matrix that joins only states with the same value of `P` has unitary blocks. -/
theorem restrict_unitary {G : Matrix n n ℂ} (hG : G ∈ unitaryGroup n ℂ)
    (h : ∀ r t, G r t ≠ 0 → (P r ↔ P t)) : restrict P G ∈ unitaryGroup {s // P s} ℂ := by
  rw [mem_unitaryGroup_iff']
  change (restrict P G)ᴴ * restrict P G = 1
  rw [← restrict_conjTranspose, ← restrict_mul_right fun r t h1 => (h r t h1).2,
    show Gᴴ * G = 1 from mem_unitaryGroup_iff'.1 hG, restrict_one]

theorem restrict_rotated {G : Matrix n n ℂ} (h : ∀ r t, G r t ≠ 0 → (P r ↔ P t))
    (A : Matrix n n ℂ) : restrict P (rotated G A) = rotated (restrict P G) (restrict P A) := by
  unfold rotated
  rw [restrict_mul_right fun r t h1 => (h r t h1).2, restrict_mul_left, restrict_conjTranspose]
  intro s r h1
  rw [conjTranspose_apply] at h1
  exact (h r s fun h2 => h1 (by rw [h2, star_zero])).2

end Block

section Reindex

omit [DecidableEq n] in
theorem submatrix_pow {m : Type*} [Fintype m] [DecidableEq m] [DecidableEq n]
    (A : Matrix n n ℂ) (e : m ≃ n) (k : ℕ) : A.submatrix e e ^ k = (A ^ k).submatrix e e := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, submatrix_mul_equiv, ← pow_succ]

theorem exp_submatrix {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix n n ℂ) (e : m ≃ n) :
    NormedSpace.exp (A.submatrix e e) = (NormedSpace.exp A).submatrix e e := by
  ext a b
  have h := hasSum_exp_apply (A.submatrix e e) a b
  simp only [submatrix_pow, submatrix_apply] at h
  exact h.unique (hasSum_exp_apply A (e a) (e b))

theorem freeEnergy_submatrix {m : Type*} [Fintype m] [DecidableEq m] (N : ℕ) (β : ℝ)
    (A : Matrix n n ℂ) (e : m ≃ n) : freeEnergy N β (A.submatrix e e) = freeEnergy N β A := by
  unfold freeEnergy
  have h : -(β : ℂ) • A.submatrix e e = (-(β : ℂ) • A).submatrix e e := rfl
  have h1 : trace ((NormedSpace.exp (-(β : ℂ) • A)).submatrix e e)
      = trace (NormedSpace.exp (-(β : ℂ) • A)) :=
    Equiv.sum_comp e fun a => NormedSpace.exp (-(β : ℂ) • A) a a
  rw [h, exp_submatrix, h1]

/-- A unitary matrix with at most one entry in each column only permutes the entries of the
comparison matrix. -/
theorem comparison_rotated_monomial {W : Matrix n n ℂ} (hW : W ∈ unitaryGroup n ℂ)
    (π : Equiv.Perm n) (h : ∀ s t, W s t ≠ 0 → s = π t) (A : Matrix n n ℂ) :
    comparison (rotated W A) = (comparison A).submatrix π π := by
  have h1 : ∀ t, ‖W (π t) t‖ = 1 := fun t => by
    have h2 := unitary_row (Unitary.star_mem hW) t
    simp only [star_apply, norm_star] at h2
    rw [Finset.sum_eq_single (π t) (fun s _ hs => by
      have h3 : W s t = 0 := by
        by_contra h4
        exact hs (h s t h4)
      rw [h3]
      norm_num) (by simp)] at h2
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2
  have h2 : ∀ s t, rotated W A s t = star (W (π s) s) * A (π s) (π t) * W (π t) t := fun s t => by
    unfold rotated
    rw [Matrix.mul_apply, Finset.sum_eq_single (π t), Matrix.mul_apply,
      Finset.sum_eq_single (π s), conjTranspose_apply]
    · intro r _ hr
      have h3 : W r s = 0 := by
        by_contra h4
        exact hr (h r s h4)
      rw [conjTranspose_apply, h3, star_zero, zero_mul]
    · simp
    · intro r _ hr
      have h3 : W r t = 0 := by
        by_contra h4
        exact hr (h r t h4)
      rw [h3, mul_zero]
    · simp
  ext s t
  rw [submatrix_apply]
  unfold comparison
  by_cases hst : s = t
  · subst hst
    rw [ite_eq_left rfl, ite_eq_left rfl, h2, mul_right_comm, Complex.star_def,
      Complex.conj_mul', h1]
    simp
  · rw [ite_eq_right hst, ite_eq_right (π.injective.ne hst), h2, norm_mul, norm_mul, norm_star,
      h1, h1, one_mul, mul_one]

end Reindex

end SignFloor
