/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SignFloor.Fock.Hubbard
public import SignFloor.Gibbs

/-!
# The rotated interaction tensor and the inverse participation ratio
-/

@[expose] public section

open Matrix

namespace SignFloor

section Gram

variable {ι α γ : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype γ]

theorem sum_norm_sq_tensor (a : ι → α → ℂ) (b : ι → γ → ℂ) :
    ((∑ x, ∑ y, ‖∑ i, a i x * b i y‖ ^ 2 : ℝ) : ℂ)
      = ∑ i, ∑ j, (∑ x, a i x * star (a j x)) * ∑ y, b i y * star (b j y) := by
  push_cast
  have h1 : ∀ x y, ((‖∑ i, a i x * b i y‖ : ℝ) : ℂ) ^ 2
      = ∑ i, ∑ j, (a i x * star (a j x)) * (b i y * star (b j y)) := fun x y => by
    rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, Complex.star_def]
    ring
  simp only [h1]
  have h2 : ∀ x, ∑ y, ∑ i, ∑ j, (a i x * star (a j x)) * (b i y * star (b j y))
      = ∑ i, ∑ j, (a i x * star (a j x)) * ∑ y, b i y * star (b j y) := fun x => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
  simp only [h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm

/-- If one family is orthonormal, then the weight of the tensor is the weight of the other. -/
theorem sum_norm_sq_right {a : ι → α → ℂ} {b : ι → γ → ℂ}
    (hb : ∀ i j, ∑ y, b i y * star (b j y) = if i = j then 1 else 0) :
    ∑ x, ∑ y, ‖∑ i, a i x * b i y‖ ^ 2 = ∑ i, ∑ x, ‖a i x‖ ^ 2 := by
  have h := sum_norm_sq_tensor a b
  simp only [hb] at h
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Complex.star_def, Complex.mul_conj'] at h
  exact_mod_cast h

theorem sum_norm_sq_left {a : ι → α → ℂ} {b : ι → γ → ℂ}
    (ha : ∀ i j, ∑ x, a i x * star (a j x) = if i = j then 1 else 0) :
    ∑ x, ∑ y, ‖∑ i, a i x * b i y‖ ^ 2 = ∑ i, ∑ y, ‖b i y‖ ^ 2 := by
  rw [Finset.sum_comm, ← sum_norm_sq_right ha]
  simp only [mul_comm]

end Gram

section Unitary

variable {M : ℕ} {u v : Matrix (Fin M) (Fin M) ℂ}

theorem unitary_row_mul (hu : u ∈ unitaryGroup (Fin M) ℂ) (i j : Fin M) :
    ∑ p, u i p * star (u j p) = if i = j then 1 else 0 := by
  have h := congrFun (congrFun (mem_unitaryGroup_iff.1 hu) i) j
  rwa [Matrix.mul_apply, Matrix.one_apply] at h

theorem unitary_column {n : Type*} [Fintype n] [DecidableEq n] {W : Matrix n n ℂ}
    (hW : W ∈ unitaryGroup n ℂ) (j : n) : ∑ i, ‖W i j‖ ^ 2 = 1 := by
  have h := unitary_row (Unitary.star_mem hW) j
  simpa [star_apply] using h

/-- The products `u*_{ip} u_{iq}`, as functions of the pair `(p, q)`, are orthonormal. -/
theorem unitary_pair_mul (hu : u ∈ unitaryGroup (Fin M) ℂ) (i j : Fin M) :
    ∑ x : Fin M × Fin M, star (u i x.1) * u i x.2 * star (star (u j x.1) * u j x.2)
      = if i = j then 1 else 0 := by
  have h1 : ∀ x : Fin M × Fin M, star (u i x.1) * u i x.2 * star (star (u j x.1) * u j x.2)
      = (u j x.1 * star (u i x.1)) * (u i x.2 * star (u j x.2)) := fun x => by
    rw [star_mul', star_star]
    ring
  simp only [h1]
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum]
  rw [← Finset.sum_mul, unitary_row_mul hu, unitary_row_mul hu]
  by_cases h : i = j
  · simp [h]
  · simp [h]

theorem norm_interactionTensor_sq (U : ℝ) (p q r s : Fin M) :
    ‖interactionTensor U u v p q r s‖ ^ 2
      = U ^ 2 * ‖∑ i, star (u i p) * u i q * (star (v i r) * v i s)‖ ^ 2 := by
  unfold interactionTensor
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem mul_participation (u : Matrix (Fin M) (Fin M) ℂ) :
    M * participation u = ∑ i, ∑ p, ‖u i p‖ ^ 4 := by
  unfold participation
  rcases Nat.eq_zero_or_pos M with h | h
  · subst h
    simp
  · have : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
    field_simp

/-- The weight of the whole tensor. -/
theorem total_weight (hu : u ∈ unitaryGroup (Fin M) ℂ) (hv : v ∈ unitaryGroup (Fin M) ℂ) (U : ℝ) :
    ∑ p, ∑ q, ∑ r, ∑ s, ‖interactionTensor U u v p q r s‖ ^ 2 = U ^ 2 * M := by
  have h1 := sum_norm_sq_right (a := fun i (x : Fin M × Fin M) => star (u i x.1) * u i x.2)
    (unitary_pair_mul hv)
  have h2 : ∑ i, ∑ x : Fin M × Fin M, ‖star (u i x.1) * u i x.2‖ ^ 2 = (M : ℝ) := by
    simp only [norm_mul, norm_star, mul_pow, Fintype.sum_prod_type, ← Finset.mul_sum,
      unitary_row hu, mul_one]
    simp
  rw [h2] at h1
  simp only [norm_interactionTensor_sq, ← Finset.mul_sum]
  rw [← h1]
  simp only [Fintype.sum_prod_type]

theorem up_diagonal_weight (hv : v ∈ unitaryGroup (Fin M) ℂ) (U : ℝ) :
    ∑ p, ∑ r, ∑ s, ‖interactionTensor U u v p p r s‖ ^ 2 = U ^ 2 * (M * participation u) := by
  have h1 := sum_norm_sq_right (a := fun i p => star (u i p) * u i p) (unitary_pair_mul hv)
  have h2 : ∀ i p, ‖star (u i p) * u i p‖ ^ 2 = ‖u i p‖ ^ 4 := fun i p => by
    rw [norm_mul, norm_star]
    ring
  simp only [h2] at h1
  simp only [norm_interactionTensor_sq, ← Finset.mul_sum]
  rw [mul_participation, ← h1]
  simp only [Fintype.sum_prod_type]

theorem interactionTensor_swap (U : ℝ) (p q r s : Fin M) :
    interactionTensor U u v p q r s = interactionTensor U v u r s p q := by
  unfold interactionTensor
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem down_diagonal_weight (hu : u ∈ unitaryGroup (Fin M) ℂ) (U : ℝ) :
    ∑ p, ∑ q, ∑ r, ‖interactionTensor U u v p q r r‖ ^ 2 = U ^ 2 * (M * participation v) := by
  rw [← up_diagonal_weight (u := v) hu U]
  simp only [interactionTensor_swap (u := v) (v := u)]
  have h : ∀ p : Fin M, ∑ q, ∑ r, ‖interactionTensor U u v p q r r‖ ^ 2
      = ∑ r, ∑ q, ‖interactionTensor U u v p q r r‖ ^ 2 := fun p => Finset.sum_comm
  simp only [h]
  rw [Finset.sum_comm]

/-- The exact identity for the weight of the entries that change both pairs. -/
theorem twoFlipWeight_eq (hu : u ∈ unitaryGroup (Fin M) ℂ) (hv : v ∈ unitaryGroup (Fin M) ℂ)
    (U : ℝ) : twoFlipWeight U u v
      = U ^ 2 * M * (1 - participation u - participation v) + diagonalWeight U u v := by
  have h1 : ∀ p q r s : Fin M,
      (if p ≠ q ∧ r ≠ s then ‖interactionTensor U u v p q r s‖ ^ 2 else 0)
        = ‖interactionTensor U u v p q r s‖ ^ 2
          - (if p = q then ‖interactionTensor U u v p q r s‖ ^ 2 else 0)
          - (if r = s then ‖interactionTensor U u v p q r s‖ ^ 2 else 0)
          + (if p = q then if r = s then ‖interactionTensor U u v p q r s‖ ^ 2 else 0 else 0) := by
    intro p q r s
    by_cases hp : p = q <;> by_cases hr : r = s <;> simp [hp, hr]
  have h2 : ∑ p : Fin M, ∑ q, ∑ r, ∑ s,
      (if p = q then ‖interactionTensor U u v p q r s‖ ^ 2 else 0)
        = U ^ 2 * (M * participation u) := by
    rw [← up_diagonal_weight hv U]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single p (fun q _ hq => by simp [hq.symm]) (by simp)]
    simp
  have h3 : ∑ p : Fin M, ∑ q, ∑ r, ∑ s,
      (if r = s then ‖interactionTensor U u v p q r s‖ ^ 2 else 0)
        = U ^ 2 * (M * participation v) := by
    rw [← down_diagonal_weight hu U]
    simp
  have h4 : ∑ p : Fin M, ∑ q, ∑ r, ∑ s,
      (if p = q then if r = s then ‖interactionTensor U u v p q r s‖ ^ 2 else 0 else 0)
        = diagonalWeight U u v := by
    unfold diagonalWeight
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single p (fun q _ hq => by simp [hq.symm]) (by simp)]
    simp
  unfold twoFlipWeight
  simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [total_weight hu hv, h2, h3, h4]
  ring

theorem offDiagonalWeight_eq (hu : u ∈ unitaryGroup (Fin M) ℂ) (hv : v ∈ unitaryGroup (Fin M) ℂ)
    (U : ℝ) : offDiagonalWeight U u v = U ^ 2 * M - diagonalWeight U u v := by
  have h1 : ∀ p q r s : Fin M,
      (if (p, r) ≠ (q, s) then ‖interactionTensor U u v p q r s‖ ^ 2 else 0)
        = ‖interactionTensor U u v p q r s‖ ^ 2
          - (if p = q then if r = s then ‖interactionTensor U u v p q r s‖ ^ 2 else 0 else 0) := by
    intro p q r s
    by_cases hp : p = q <;> by_cases hr : r = s <;> simp [hp, hr]
  have h4 : ∑ p : Fin M, ∑ q, ∑ r, ∑ s,
      (if p = q then if r = s then ‖interactionTensor U u v p q r s‖ ^ 2 else 0 else 0)
        = diagonalWeight U u v := by
    unfold diagonalWeight
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single p (fun q _ hq => by simp [hq.symm]) (by simp)]
    simp
  unfold offDiagonalWeight
  simp only [h1, Finset.sum_sub_distrib]
  rw [total_weight hu hv, h4]

/-- The square of a weighted mean is at most the weighted mean of the squares. -/
theorem sq_mean_le {ι : Type*} (s : Finset ι) {w x : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    (h1 : ∑ i ∈ s, w i = 1) : (∑ i ∈ s, w i * x i) ^ 2 ≤ ∑ i ∈ s, w i * x i ^ 2 := by
  obtain ⟨m, hm⟩ : ∃ m, m = ∑ i ∈ s, w i * x i := ⟨_, rfl⟩
  have h2 : 0 ≤ ∑ i ∈ s, w i * (x i - m) ^ 2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  have h3 : ∑ i ∈ s, w i * (x i - m) ^ 2
      = ∑ i ∈ s, w i * x i ^ 2 - 2 * m * ∑ i ∈ s, w i * x i + m ^ 2 * ∑ i ∈ s, w i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h3, h1, ← hm] at h2
  rw [← hm]
  linarith

theorem diagonalWeight_le_down (hu : u ∈ unitaryGroup (Fin M) ℂ) (U : ℝ) :
    diagonalWeight U u v ≤ U ^ 2 * M * participation v := by
  have h1 : ∀ p r, ‖interactionTensor U u v p p r r‖ ^ 2
      = U ^ 2 * (∑ i, ‖u i p‖ ^ 2 * ‖v i r‖ ^ 2) ^ 2 := fun p r => by
    rw [norm_interactionTensor_sq]
    congr 2
    have h2 : ∑ i, star (u i p) * u i p * (star (v i r) * v i r)
        = ((∑ i, ‖u i p‖ ^ 2 * ‖v i r‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.star_def, Complex.conj_mul', Complex.conj_mul']
    rw [h2, Complex.norm_real, Real.norm_of_nonneg
      (Finset.sum_nonneg fun i _ => by positivity)]
  unfold diagonalWeight
  simp only [h1, ← Finset.mul_sum]
  rw [mul_assoc, mul_participation]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg U)
  calc ∑ p, ∑ r, (∑ i, ‖u i p‖ ^ 2 * ‖v i r‖ ^ 2) ^ 2
      ≤ ∑ p, ∑ r, ∑ i, ‖u i p‖ ^ 2 * (‖v i r‖ ^ 2) ^ 2 :=
        Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun r _ =>
          sq_mean_le _ (fun i _ => by positivity) (unitary_column hu p)
    _ = ∑ i, ∑ r, (∑ p, ‖u i p‖ ^ 2) * (‖v i r‖ ^ 2) ^ 2 := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        have h3 : ∀ r : Fin M, ∑ p, ∑ i, ‖u i p‖ ^ 2 * (‖v i r‖ ^ 2) ^ 2
            = ∑ i, ∑ p, ‖u i p‖ ^ 2 * (‖v i r‖ ^ 2) ^ 2 := fun r => Finset.sum_comm
        simp only [h3]
        rw [Finset.sum_comm]
    _ = ∑ i, ∑ r, ‖v i r‖ ^ 4 := by
        simp only [unitary_row hu, one_mul, ← pow_mul]

theorem diagonalWeight_swap (U : ℝ) : diagonalWeight U u v = diagonalWeight U v u := by
  unfold diagonalWeight
  rw [Finset.sum_comm]
  simp only [interactionTensor_swap (u := v) (v := u)]

/-- The weight of the diagonal entries is at most `U² M` times the smaller participation ratio. -/
theorem diagonalWeight_le (hu : u ∈ unitaryGroup (Fin M) ℂ) (hv : v ∈ unitaryGroup (Fin M) ℂ)
    (U : ℝ) : diagonalWeight U u v ≤ U ^ 2 * M * min (participation u) (participation v) := by
  rcases min_choice (participation u) (participation v) with h | h <;> rw [h]
  · rw [diagonalWeight_swap]
    exact diagonalWeight_le_down hv U
  · exact diagonalWeight_le_down hu U

theorem participation_le_one (hu : u ∈ unitaryGroup (Fin M) ℂ) : participation u ≤ 1 := by
  unfold participation
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg M)
  have h1 : ∀ i, ∑ p, ‖u i p‖ ^ 4 ≤ 1 := fun i => by
    rw [← unitary_row hu i]
    refine Finset.sum_le_sum fun p _ => ?_
    have h2 : ‖u i p‖ ^ 2 ≤ 1 := by
      rw [← unitary_row hu i]
      exact Finset.single_le_sum (f := fun p => ‖u i p‖ ^ 2) (fun p _ => sq_nonneg _)
        (Finset.mem_univ p)
    calc ‖u i p‖ ^ 4 = ‖u i p‖ ^ 2 * ‖u i p‖ ^ 2 := by ring
      _ ≤ ‖u i p‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = ‖u i p‖ ^ 2 := mul_one _
  refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
  simp

/-- The participation ratio measures the distance to uniform moduli. -/
theorem participation_sub (hu : u ∈ unitaryGroup (Fin M) ℂ) (hM : 1 ≤ M) :
    participation u - 1 / M = (∑ i, ∑ p, (‖u i p‖ ^ 2 - 1 / M) ^ 2) / M := by
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h1 : ∀ i, ∑ p, (‖u i p‖ ^ 2 - 1 / (M : ℝ)) ^ 2 = ∑ p, ‖u i p‖ ^ 4 - 1 / M := fun i => by
    have h2 : ∀ p, (‖u i p‖ ^ 2 - 1 / (M : ℝ)) ^ 2
        = ‖u i p‖ ^ 4 - 2 / M * ‖u i p‖ ^ 2 + 1 / M * (1 / M) := fun p => by ring
    simp only [h2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      unitary_row hu, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  simp only [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  unfold participation
  field_simp

theorem le_participation (hu : u ∈ unitaryGroup (Fin M) ℂ) (hM : 1 ≤ M) :
    1 / M ≤ participation u := by
  rw [← sub_nonneg, participation_sub hu hM]
  positivity

theorem participation_eq_inv_iff (hu : u ∈ unitaryGroup (Fin M) ℂ) (hM : 1 ≤ M) :
    participation u = 1 / M ↔ ∀ i p, ‖u i p‖ ^ 2 = 1 / M := by
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [← sub_eq_zero, participation_sub hu hM, div_eq_zero_iff, or_iff_left hM',
    Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun p _ => sq_nonneg _]
  simp only [Finset.mem_univ, true_implies]
  refine forall_congr' fun i => ?_
  rw [Finset.sum_eq_zero_iff_of_nonneg fun p _ => sq_nonneg _]
  simp only [Finset.mem_univ, true_implies, sq_eq_zero_iff, sub_eq_zero]

theorem IsMonomial.participation_eq (hu : IsMonomial u) (hM : 1 ≤ M) : participation u = 1 := by
  obtain ⟨σ, θ, h1, h2⟩ := hu
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h3 : ∀ i p, ‖u i p‖ ^ 4 = if p = σ i then 1 else 0 := fun i p => by
    rw [h2]
    split_ifs
    · rw [h1, one_pow]
    · simp
  unfold participation
  simp [h3, hM']

theorem isMonomial_of_participation (hu : u ∈ unitaryGroup (Fin M) ℂ) (hM : 1 ≤ M)
    (h : participation u = 1) : IsMonomial u := by
  have hx : ∀ i p, ‖u i p‖ ^ 2 ≤ 1 := fun i p => by
    rw [← unitary_row hu i]
    exact Finset.single_le_sum (f := fun p => ‖u i p‖ ^ 2) (fun p _ => sq_nonneg _)
      (Finset.mem_univ p)
  have h1 : ∑ i, ∑ p, (‖u i p‖ ^ 2 - ‖u i p‖ ^ 4) = 0 := by
    have h2 := mul_participation u
    rw [h, mul_one] at h2
    simp only [Finset.sum_sub_distrib, unitary_row hu, ← h2]
    simp
  have hnn : ∀ i p, 0 ≤ ‖u i p‖ ^ 2 - ‖u i p‖ ^ 4 := fun i p => by
    nlinarith [hx i p, sq_nonneg ‖u i p‖]
  have h2 : ∀ i p, ‖u i p‖ = 0 ∨ ‖u i p‖ = 1 := fun i p => by
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun p _ =>
      hnn i p).1 h1 i (Finset.mem_univ i)
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun p _ => hnn i p).1 h3 p (Finset.mem_univ p)
    have h5 : ‖u i p‖ ^ 2 * (1 - ‖u i p‖ ^ 2) = 0 := by linear_combination h4
    rcases mul_eq_zero.1 h5 with h6 | h6
    · exact Or.inl (pow_eq_zero_iff two_ne_zero |>.1 h6)
    · exact Or.inr ((pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by linarith))
  have hex : ∀ i, ∃ p, ‖u i p‖ = 1 := fun i => by
    by_contra h3
    push Not at h3
    have h4 := unitary_row hu i
    rw [Finset.sum_eq_zero fun p _ => by rw [(h2 i p).resolve_right (h3 p)]; norm_num] at h4
    exact zero_ne_one h4
  choose f hf using hex
  have hrow : ∀ i p, p ≠ f i → u i p = 0 := fun i p hp => by
    have h4 := unitary_row hu i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (f i)), hf, one_pow, add_eq_left,
      Finset.sum_eq_zero_iff_of_nonneg fun p _ => sq_nonneg _] at h4
    simpa using h4 p (Finset.mem_erase.2 ⟨hp, Finset.mem_univ p⟩)
  have hinj : Function.Injective f := fun i j hij => by
    by_contra hne
    have h4 := unitary_column hu (f i)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hf, one_pow, add_eq_left,
      Finset.sum_eq_zero_iff_of_nonneg fun p _ => sq_nonneg _] at h4
    have h5 := h4 j (Finset.mem_erase.2 ⟨fun h => hne h.symm, Finset.mem_univ j⟩)
    rw [hij, hf] at h5
    norm_num at h5
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), fun i => u i (f i), hf,
    fun i p => ?_⟩
  by_cases hp : p = f i
  · simp [hp]
  · simp [hp, hrow i p hp]

/-- The participation ratio is `1` exactly for permutations times phases. -/
theorem participation_eq_one_iff (hu : u ∈ unitaryGroup (Fin M) ℂ) (hM : 1 ≤ M) :
    participation u = 1 ↔ IsMonomial u :=
  ⟨isMonomial_of_participation hu hM, fun h => h.participation_eq hM⟩

theorem interactionTensor_of_monomial (hu : IsMonomial u) (hv : IsMonomial v) (U : ℝ)
    {p q r s : Fin M} (h : (p, r) ≠ (q, s)) : interactionTensor U u v p q r s = 0 := by
  obtain ⟨σ, θ, -, h2⟩ := hu
  obtain ⟨τ, η, -, h4⟩ := hv
  unfold interactionTensor
  rw [Finset.sum_eq_zero, mul_zero]
  intro i _
  rw [h2, h2, h4, h4]
  by_cases hp : p = σ i <;> by_cases hq : q = σ i <;> by_cases hr : r = τ i <;>
    by_cases hs : s = τ i <;> simp_all

theorem offDiagonalWeight_of_monomial (hu : IsMonomial u) (hv : IsMonomial v) (U : ℝ) :
    offDiagonalWeight U u v = 0 := by
  unfold offDiagonalWeight
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun r _ =>
    Finset.sum_eq_zero fun s _ => ?_
  split_ifs with h
  · rw [interactionTensor_of_monomial hu hv U h]
    simp
  · rfl

end Unitary

end SignFloor
