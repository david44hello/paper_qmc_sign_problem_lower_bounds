/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SignFloor.Paper.Lemma1

/-!
# Theorem 6: continuity in a parameter and inheritance of a cusp
-/

@[expose] public section

open Matrix Filter Topology
open scoped ComplexOrder

namespace SignFloor

variable {n : Type*} [Fintype n] [DecidableEq n]

section Norms

theorem opNorm_eq {A : Matrix n n ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v : n → ℂ, ∑ a, ‖(A *ᵥ v) a‖ ^ 2 ≤ c ^ 2 * ∑ a, ‖v a‖ ^ 2) {v : n → ℂ} (hv : v ≠ 0)
    (he : ∑ a, ‖(A *ᵥ v) a‖ ^ 2 = c ^ 2 * ∑ a, ‖v a‖ ^ 2) : opNorm A = c := by
  have hn : ∀ w : EuclideanSpace ℂ n, ‖toEuclideanCLM (n := n) (𝕜 := ℂ) A w‖ ^ 2
      = ∑ a, ‖(A *ᵥ (WithLp.ofLp w)) a‖ ^ 2 := fun w => by
    rw [EuclideanSpace.norm_sq_eq]
    rfl
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ hc fun w => ?_
    refine le_of_sq_le_sq ?_ (mul_nonneg hc (norm_nonneg _))
    rw [hn, mul_pow, EuclideanSpace.norm_sq_eq]
    exact h _
  · let w : EuclideanSpace ℂ n := WithLp.toLp 2 v
    have hw : 0 < ‖w‖ := norm_pos_iff.2 fun h0 => hv (congrArg WithLp.ofLp h0)
    have h1 := (toEuclideanCLM (n := n) (𝕜 := ℂ) A).le_opNorm w
    have h2 : ‖toEuclideanCLM (n := n) (𝕜 := ℂ) A w‖ = c * ‖w‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _)), hn, mul_pow,
        EuclideanSpace.norm_sq_eq]
      exact he
    rw [h2] at h1
    exact le_of_mul_le_mul_right h1 hw

theorem opNorm_nonneg (A : Matrix n n ℂ) : 0 ≤ opNorm A := norm_nonneg _

theorem form_le_opNorm (A : Matrix n n ℂ) {φ : n → ℂ} (hφ : ∑ a, ‖φ a‖ ^ 2 = 1) :
    |(star φ ⬝ᵥ A *ᵥ φ).re| ≤ opNorm A := by
  let w : EuclideanSpace ℂ n := WithLp.toLp 2 φ
  have hw : ‖w‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, one_pow]
    exact hφ
  have h1 : star φ ⬝ᵥ A *ᵥ φ = inner ℂ w (toEuclideanCLM (n := n) (𝕜 := ℂ) A w) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  rw [h1]
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  rw [hw, one_mul]
  have h2 := (toEuclideanCLM (n := n) (𝕜 := ℂ) A).le_opNorm w
  rwa [hw, mul_one] at h2

omit [DecidableEq n] in
theorem frobeniusNorm_nonneg (A : Matrix n n ℂ) : 0 ≤ frobeniusNorm A := Real.sqrt_nonneg _

omit [DecidableEq n] in
theorem frobeniusNorm_sq (A : Matrix n n ℂ) :
    frobeniusNorm A ^ 2 = ∑ a, ∑ b, ‖A a b‖ ^ 2 := Real.sq_sqrt (by positivity)

omit [DecidableEq n] in
theorem frobeniusNorm_mono {A B : Matrix n n ℂ} (h : ∀ a b, ‖A a b‖ ≤ ‖B a b‖) :
    frobeniusNorm A ≤ frobeniusNorm B :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
    pow_le_pow_left₀ (norm_nonneg _) (h a b) 2)

theorem opNorm_le_frobeniusNorm (A : Matrix n n ℂ) : opNorm A ≤ frobeniusNorm A := by
  refine ContinuousLinearMap.opNorm_le_bound _ (frobeniusNorm_nonneg A) fun w => ?_
  refine le_of_sq_le_sq ?_ (mul_nonneg (frobeniusNorm_nonneg A) (norm_nonneg _))
  rw [mul_pow, frobeniusNorm_sq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  change ‖∑ b, A a b * w b‖ ^ 2 ≤ _
  calc ‖∑ b, A a b * w b‖ ^ 2 ≤ (∑ b, ‖A a b‖ * ‖w b‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _)
          ((norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun b _ => norm_mul _ _))) 2
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem frobeniusNorm_le_opNorm (A : Matrix n n ℂ) :
    frobeniusNorm A ≤ √(Fintype.card n) * opNorm A := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (opNorm_nonneg A))
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), frobeniusNorm_sq, Finset.sum_comm]
  have h : ∀ b ∈ Finset.univ, ∑ a, ‖A a b‖ ^ 2 ≤ opNorm A ^ 2 := by
    intro b _
    have h1 := (toEuclideanCLM (n := n) (𝕜 := ℂ) A).le_opNorm (EuclideanSpace.single b 1)
    have h0 : ‖(EuclideanSpace.single b 1 : EuclideanSpace ℂ n)‖ = 1 := by simp
    rw [h0, mul_one] at h1
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [EuclideanSpace.norm_sq_eq] at h2
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_)) h2
    rw [ofLp_toEuclideanCLM]
    simp
  refine (Finset.sum_le_card_nsmul _ _ _ h).trans (le_of_eq ?_)
  rw [Finset.card_univ, nsmul_eq_mul]

end Norms

section Energy

theorem minEigenvalue_sub_le {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    |minEigenvalue A - minEigenvalue B| ≤ opNorm (A - B) := by
  have key : ∀ {A B : Matrix n n ℂ}, A.IsHermitian → B.IsHermitian →
      minEigenvalue A - minEigenvalue B ≤ opNorm (A - B) := by
    intro A B hA hB
    rcases isEmpty_or_nonempty n with h | h
    · have : A = B := by
        ext a
        exact h.elim a
      rw [this, sub_self]
      exact opNorm_nonneg _
    · obtain ⟨φ, h1, h2⟩ := exists_ground_vector hB
      have h3 := minEigenvalue_le hA φ
      have h4 := le_of_abs_le (form_le_opNorm (A - B) h1)
      rw [h1, mul_one] at h3
      rw [sub_mulVec, dotProduct_sub, Complex.sub_re, h2] at h4
      linarith
  rw [abs_sub_le_iff]
  refine ⟨key hA hB, (key hB hA).trans (le_of_eq ?_)⟩
  unfold opNorm
  rw [← neg_sub A B, map_neg, norm_neg]

theorem comparison_sub_le (A B : Matrix n n ℂ) (a b : n) :
    ‖(comparison A - comparison B) a b‖ ≤ ‖(A - B) a b‖ := by
  rw [Matrix.sub_apply, Matrix.sub_apply]
  unfold comparison
  split_ifs with h
  · subst h
    exact le_rfl
  · rw [← neg_sub', norm_neg, ← Complex.ofReal_sub, Complex.norm_real]
    exact abs_norm_sub_norm_le _ _

theorem frobeniusNorm_rotated {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    frobeniusNorm (rotated U A) = frobeniusNorm A := by
  have key : ∀ B : Matrix n n ℂ, ((∑ a, ∑ b, ‖B a b‖ ^ 2 : ℝ) : ℂ) = trace (B * Bᴴ) := by
    intro B
    rw [trace, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [diag_apply, Matrix.mul_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [conjTranspose_apply, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hUU : U * Uᴴ = 1 := mem_unitaryGroup_iff.1 hU
  unfold frobeniusNorm
  congr 1
  apply Complex.ofReal_injective
  rw [key, key]
  unfold rotated
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
  calc trace (Uᴴ * A * U * (Uᴴ * (Aᴴ * U))) = trace (Uᴴ * (A * (U * Uᴴ) * Aᴴ * U)) := by
        simp only [mul_assoc]
    _ = trace (A * Aᴴ * (U * Uᴴ)) := by
        rw [hUU, mul_one, trace_mul_comm]
        simp only [mul_assoc, hUU]
    _ = trace (A * Aᴴ) := by rw [hUU, mul_one]

theorem family_isHermitian {H₀ H₁ : Matrix n n ℂ} (h₀ : H₀.IsHermitian) (h₁ : H₁.IsHermitian)
    (g : ℝ) : (H₀ + (g : ℂ) • H₁).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [conjTranspose_add, conjTranspose_smul, h₀.eq, h₁.eq]
  simp

theorem opNorm_smul (c : ℝ) (A : Matrix n n ℂ) : opNorm ((c : ℂ) • A) = |c| * opNorm A := by
  unfold opNorm
  rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]

omit [DecidableEq n] in
theorem frobeniusNorm_smul (c : ℝ) (A : Matrix n n ℂ) :
    frobeniusNorm ((c : ℂ) • A) = |c| * frobeniusNorm A := by
  rw [← sq_eq_sq₀ (frobeniusNorm_nonneg _) (mul_nonneg (abs_nonneg _) (frobeniusNorm_nonneg _)),
    mul_pow, frobeniusNorm_sq, frobeniusNorm_sq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]

/-- Uniform Lipschitz bound for the comparison ground energies, for each unitary. -/
theorem comparison_family_lipschitz {H₀ H₁ : Matrix n n ℂ} (h₀ : H₀.IsHermitian)
    (h₁ : H₁.IsHermitian) {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) (g g' : ℝ) :
    |minEigenvalue (comparison (rotated U (H₀ + (g : ℂ) • H₁)))
      - minEigenvalue (comparison (rotated U (H₀ + (g' : ℂ) • H₁)))|
      ≤ frobeniusNorm H₁ * |g - g'| := by
  refine (minEigenvalue_sub_le
    (comparison_isHermitian (rotated_isHermitian U (family_isHermitian h₀ h₁ g)))
    (comparison_isHermitian (rotated_isHermitian U (family_isHermitian h₀ h₁ g')))).trans ?_
  refine (opNorm_le_frobeniusNorm _).trans ?_
  refine (frobeniusNorm_mono (comparison_sub_le _ _)).trans (le_of_eq ?_)
  have h : rotated U (H₀ + (g : ℂ) • H₁) - rotated U (H₀ + (g' : ℂ) • H₁)
      = rotated U (((g - g' : ℝ) : ℂ) • H₁) := by
    unfold rotated
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    push_cast
    module
  rw [h, frobeniusNorm_rotated hU, frobeniusNorm_smul, mul_comm]

end Energy

section Statements

theorem ceiling_bddAbove (G : Subgroup (unitaryGroup n ℂ)) (N : ℕ) {H : Matrix n n ℂ}
    (hH : H.IsHermitian) : BddAbove (Set.range fun U : G =>
      minEigenvalue (comparison (rotated U.1.1 H)) / N) :=
  ⟨minEigenvalue H / N, by
    rintro _ ⟨U, rfl⟩
    exact (lemma_1_i_general hH U.1.2 N).2.1⟩

set_option linter.unusedVariables false in -- the conditions name the domain, the proof does not need all of them
/-- **Theorem 6 (i).** For Hermitian `H₀`, `H₁` with at least one basis state, `N ≥ 1` sites and
`H(g) = H₀ + g H₁`: the ground energy density is
concave in `g` and Lipschitz with constant `‖H₁‖_op / N`. The supremum of the comparison ground
energy densities over a group `G` of unitaries is Lipschitz with constant `‖H₁‖_F / N`, because the
comparison matrices move by at most `‖H₁‖_F |g - g'|` in Frobenius norm, uniformly in the unitary.
Compactness of `G` is not needed. -/
theorem theorem_6_i [Nonempty n] {H₀ H₁ : Matrix n n ℂ} (h₀ : H₀.IsHermitian)
    (h₁ : H₁.IsHermitian) (G : Subgroup (unitaryGroup n ℂ)) {N : ℕ} (hN : 1 ≤ N) :
    ConcaveOn ℝ Set.univ (familyEnergy N H₀ H₁) ∧
    (∀ g g' : ℝ, |familyEnergy N H₀ H₁ g - familyEnergy N H₀ H₁ g'|
      ≤ opNorm H₁ / N * |g - g'|) ∧
    (∀ g g' : ℝ, |familyCeiling G N H₀ H₁ g - familyCeiling G N H₀ H₁ g'|
      ≤ frobeniusNorm H₁ / N * |g - g'|) ∧
    (∀ U ∈ unitaryGroup n ℂ, ∀ g g' : ℝ,
      frobeniusNorm (comparison (rotated U (H₀ + (g : ℂ) • H₁))
        - comparison (rotated U (H₀ + (g' : ℂ) • H₁))) ≤ frobeniusNorm H₁ * |g - g'|) ∧
    frobeniusNorm H₁ ≤ √(Fintype.card n) * opNorm H₁ := by
  have hdiff : ∀ g g' : ℝ, (H₀ + (g : ℂ) • H₁) - (H₀ + (g' : ℂ) • H₁)
      = ((g - g' : ℝ) : ℂ) • H₁ := fun g g' => by
    push_cast
    module
  refine ⟨⟨convex_univ, ?_⟩, fun g g' => ?_, fun g g' => ?_, fun U hU g g' => ?_,
    frobeniusNorm_le_opNorm H₁⟩
  · intro g _ g' _ s t hs ht hst
    unfold familyEnergy
    rcases isEmpty_or_nonempty n with h | h
    · have h0 : ∀ A : Matrix n n ℂ, minEigenvalue A = 0 := fun A => by
        unfold minEigenvalue
        rw [spectrum.of_subsingleton, Real.sInf_empty]
      simp [h0]
    · obtain ⟨φ, h1, h2⟩ := exists_ground_vector (family_isHermitian h₀ h₁ (s • g + t • g'))
      have h3 := minEigenvalue_le (family_isHermitian h₀ h₁ g) φ
      have h4 := minEigenvalue_le (family_isHermitian h₀ h₁ g') φ
      rw [h1, mul_one] at h3 h4
      have h5 : H₀ + ((s • g + t • g' : ℝ) : ℂ) • H₁
          = (s : ℂ) • (H₀ + (g : ℂ) • H₁) + (t : ℂ) • (H₀ + (g' : ℂ) • H₁) := by
        have h6 : (s : ℂ) + (t : ℂ) = 1 := by exact_mod_cast congrArg Complex.ofReal hst
        have h7 : H₀ = ((s : ℂ) + (t : ℂ)) • H₀ := by rw [h6, one_smul]
        conv_lhs => rw [h7]
        simp only [smul_eq_mul]
        push_cast
        module
      rw [← h2, h5, add_mulVec, dotProduct_add, smul_mulVec, smul_mulVec, dotProduct_smul,
        dotProduct_smul, Complex.add_re]
      simp only [smul_eq_mul, Complex.re_ofReal_mul]
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
      exact div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left h3 hs)
        (mul_le_mul_of_nonneg_left h4 ht)) (Nat.cast_nonneg _)
  · have h := minEigenvalue_sub_le (family_isHermitian h₀ h₁ g) (family_isHermitian h₀ h₁ g')
    rw [hdiff, opNorm_smul] at h
    unfold familyEnergy
    rw [← sub_div, abs_div, Nat.abs_cast, div_mul_eq_mul_div, mul_comm (opNorm H₁)]
    exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)
  · have key : ∀ g g' : ℝ, familyCeiling G N H₀ H₁ g
        ≤ familyCeiling G N H₀ H₁ g' + frobeniusNorm H₁ / N * |g - g'| := by
      intro g g'
      refine ciSup_le fun U => ?_
      have h1 := le_ciSup (ceiling_bddAbove G N (family_isHermitian h₀ h₁ g')) U
      have h2 := le_of_abs_le (comparison_family_lipschitz h₀ h₁ U.1.2 g g')
      have h3 := div_le_div_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) N)
      rw [sub_div, mul_div_right_comm] at h3
      unfold familyCeiling
      linarith
    rw [abs_sub_le_iff]
    refine ⟨by linarith [key g g'], ?_⟩
    have h := key g' g
    rw [abs_sub_comm] at h
    linarith
  · refine (frobeniusNorm_mono (comparison_sub_le _ _)).trans (le_of_eq ?_)
    have h : rotated U (H₀ + (g : ℂ) • H₁) - rotated U (H₀ + (g' : ℂ) • H₁)
        = rotated U (((g - g' : ℝ) : ℂ) • H₁) := by
      rw [← hdiff]
      unfold rotated
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    rw [h, frobeniusNorm_rotated hU, frobeniusNorm_smul, mul_comm]

/-- **Theorem 6 (i), the operator norm.** The passage to the comparison matrix can increase the
operator norm: for this Hermitian matrix from `√3` to `2`. -/
theorem theorem_6_i_operator_norm :
    let A : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, Complex.I; 1, 0, 1; -Complex.I, 1, 0]
    A.IsHermitian ∧ opNorm A = √3 ∧ opNorm (comparison A) = 2 := by
  intro A
  have hB : comparison A = !![0, -1, -1; -1, 0, -1; -1, -1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [comparison, A]
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  · refine opNorm_eq (Real.sqrt_nonneg _) (fun v => ?_) (v := ![1, 0, 1]) ?_ ?_
    · rw [Real.sq_sqrt (by norm_num)]
      simp only [Fin.sum_univ_three, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, A, mulVec,
        dotProduct]
      simp
      nlinarith [sq_nonneg ((v 0).re + (v 1).im - (v 2).re),
        sq_nonneg ((v 0).im - (v 1).re - (v 2).im)]
    · intro h
      simpa using congrFun h 0
    · rw [Real.sq_sqrt (by norm_num)]
      simp [Fin.sum_univ_three, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, A, mulVec,
        dotProduct]
      norm_num
  · rw [hB]
    refine opNorm_eq zero_le_two (fun v => ?_) (v := ![1, 1, 1]) ?_ ?_
    · simp only [Fin.sum_univ_three, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, mulVec,
        dotProduct]
      simp
      nlinarith [sq_nonneg ((v 0).re - (v 1).re), sq_nonneg ((v 0).re - (v 2).re),
        sq_nonneg ((v 1).re - (v 2).re), sq_nonneg ((v 0).im - (v 1).im),
        sq_nonneg ((v 0).im - (v 2).im), sq_nonneg ((v 1).im - (v 2).im)]
    · intro h
      simpa using congrFun h 0
    · simp [Fin.sum_univ_three, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, mulVec,
        dotProduct]
      norm_num

theorem familyCost_eq {H₀ H₁ : Matrix n n ℂ} (h₀ : H₀.IsHermitian) (h₁ : H₁.IsHermitian)
    (G : Subgroup (unitaryGroup n ℂ)) (N : ℕ) (g : ℝ) :
    familyCost G N H₀ H₁ g = familyEnergy N H₀ H₁ g - familyCeiling G N H₀ H₁ g := by
  have hH := family_isHermitian h₀ h₁ g
  apply le_antisymm
  · have h : familyCeiling G N H₀ H₁ g ≤ familyEnergy N H₀ H₁ g - familyCost G N H₀ H₁ g := by
      refine ciSup_le fun U => ?_
      have hb : BddBelow (Set.range fun U : G => groundCost N (H₀ + (g : ℂ) • H₁) U.1.1) :=
        ⟨0, by
          rintro _ ⟨U, rfl⟩
          exact (lemma_1_i_general hH U.1.2 N).2.2.1⟩
      have h2 := ciInf_le hb U
      unfold familyCost familyEnergy
      unfold groundCost at h2 ⊢
      linarith
    linarith
  · refine le_ciInf fun U => ?_
    have h := le_ciSup (ceiling_bddAbove G N hH) U
    unfold groundCost
    unfold familyEnergy familyCeiling
    linarith

set_option linter.unusedVariables false in -- the conditions name the domain, the proof does not need all of them
/-- **Theorem 6 (ii).** For at least one basis state and `N ≥ 1` sites the infimum of the comparison
costs over `G` is the difference of the two energies.
Let the ground energy density have one-sided derivatives `a` and `b` at `g_c` with a downward jump
`b - a < 0`. If the ceiling has one-sided derivatives with a strictly smaller downward jump, in
particular if it is differentiable at `g_c`, then the least cost has one-sided derivatives with a
negative jump, and it is not differentiable at `g_c`. -/
theorem theorem_6_ii [Nonempty n] {H₀ H₁ : Matrix n n ℂ} (h₀ : H₀.IsHermitian)
    (h₁ : H₁.IsHermitian) (G : Subgroup (unitaryGroup n ℂ)) {N : ℕ} (hN : 1 ≤ N) :
    (∀ g, familyCost G N H₀ H₁ g = familyEnergy N H₀ H₁ g - familyCeiling G N H₀ H₁ g) ∧
    ∀ gc a b : ℝ, HasDerivWithinAt (familyEnergy N H₀ H₁) a (Set.Iic gc) gc →
      HasDerivWithinAt (familyEnergy N H₀ H₁) b (Set.Ici gc) gc → b - a < 0 →
      (∀ a' b' : ℝ, HasDerivWithinAt (familyCeiling G N H₀ H₁) a' (Set.Iic gc) gc →
        HasDerivWithinAt (familyCeiling G N H₀ H₁) b' (Set.Ici gc) gc → b - a < b' - a' →
        HasDerivWithinAt (familyCost G N H₀ H₁) (a - a') (Set.Iic gc) gc ∧
        HasDerivWithinAt (familyCost G N H₀ H₁) (b - b') (Set.Ici gc) gc ∧
        (b - b') - (a - a') < 0 ∧ ¬ DifferentiableAt ℝ (familyCost G N H₀ H₁) gc) ∧
      (DifferentiableAt ℝ (familyCeiling G N H₀ H₁) gc →
        (∃ c d : ℝ, HasDerivWithinAt (familyCost G N H₀ H₁) c (Set.Iic gc) gc ∧
          HasDerivWithinAt (familyCost G N H₀ H₁) d (Set.Ici gc) gc ∧ d - c = b - a) ∧
        ¬ DifferentiableAt ℝ (familyCost G N H₀ H₁) gc) := by
  have hE := familyCost_eq h₀ h₁ G N
  have hfun : familyCost G N H₀ H₁
      = fun g => familyEnergy N H₀ H₁ g - familyCeiling G N H₀ H₁ g := funext hE
  refine ⟨hE, fun gc a b ha hb hab => ?_⟩
  have key : ∀ a' b' : ℝ, HasDerivWithinAt (familyCeiling G N H₀ H₁) a' (Set.Iic gc) gc →
      HasDerivWithinAt (familyCeiling G N H₀ H₁) b' (Set.Ici gc) gc → b - a < b' - a' →
      HasDerivWithinAt (familyCost G N H₀ H₁) (a - a') (Set.Iic gc) gc ∧
      HasDerivWithinAt (familyCost G N H₀ H₁) (b - b') (Set.Ici gc) gc ∧
      (b - b') - (a - a') < 0 ∧ ¬ DifferentiableAt ℝ (familyCost G N H₀ H₁) gc := by
    intro a' b' ha' hb' hlt
    have e1 : HasDerivWithinAt (familyCost G N H₀ H₁) (a - a') (Set.Iic gc) gc := by
      rw [hfun]
      exact ha.sub ha'
    have e2 : HasDerivWithinAt (familyCost G N H₀ H₁) (b - b') (Set.Ici gc) gc := by
      rw [hfun]
      exact hb.sub hb'
    refine ⟨e1, e2, by linarith, fun hd => ?_⟩
    have e3 := hd.hasDerivAt.hasDerivWithinAt (s := Set.Iic gc)
    have e4 := hd.hasDerivAt.hasDerivWithinAt (s := Set.Ici gc)
    have e5 := (uniqueDiffWithinAt_Iic gc).eq_deriv _ e1 e3
    have e6 := (uniqueDiffWithinAt_Ici gc).eq_deriv _ e2 e4
    linarith
  refine ⟨key, fun hd => ?_⟩
  obtain ⟨e1, e2, -, e4⟩ := key _ _ (hd.hasDerivAt.hasDerivWithinAt (s := Set.Iic gc))
    (hd.hasDerivAt.hasDerivWithinAt (s := Set.Ici gc)) (by linarith)
  exact ⟨⟨_, _, e1, e2, by ring⟩, e4⟩

theorem minEigenvalue_pauli_z (g : ℝ) : minEigenvalue ((g : ℂ) • pauli 2) = -|g| := by
  have hH : ((g : ℂ) • pauli 2).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_smul, (pauli_isHermitian 2).eq]
    simp
  have hf : ∀ φ : Fin 2 → ℂ, (star φ ⬝ᵥ ((g : ℂ) • pauli 2) *ᵥ φ).re
      = g * (‖φ 0‖ ^ 2 - ‖φ 1‖ ^ 2) := by
    intro φ
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [pauli, dotProduct, mulVec, Fin.sum_univ_two]
    ring
  apply le_antisymm
  · have h1 := minEigenvalue_le hH ![1, 0]
    have h2 := minEigenvalue_le hH ![0, 1]
    have e1 : ∑ a, ‖(![1, 0] : Fin 2 → ℂ) a‖ ^ 2 = 1 := by simp [Fin.sum_univ_two]
    have e2 : ∑ a, ‖(![0, 1] : Fin 2 → ℂ) a‖ ^ 2 = 1 := by simp [Fin.sum_univ_two]
    have e3 : g * (‖(![1, 0] : Fin 2 → ℂ) 0‖ ^ 2 - ‖(![1, 0] : Fin 2 → ℂ) 1‖ ^ 2) = g := by simp
    have e4 : g * (‖(![0, 1] : Fin 2 → ℂ) 0‖ ^ 2 - ‖(![0, 1] : Fin 2 → ℂ) 1‖ ^ 2) = -g := by simp
    rw [hf, e1, mul_one, e3] at h1
    rw [hf, e2, mul_one, e4] at h2
    rcases abs_cases g with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  · obtain ⟨φ, h1, h2⟩ := exists_ground_vector hH
    rw [← h2, hf]
    rw [Fin.sum_univ_two] at h1
    have h3 : |g * (‖φ 0‖ ^ 2 - ‖φ 1‖ ^ 2)| ≤ |g| := by
      rw [abs_mul]
      refine mul_le_of_le_one_right (abs_nonneg _) ?_
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg ‖φ 0‖, sq_nonneg ‖φ 1‖]
    linarith [(abs_le.1 h3).1]

/-- **Theorem 6 (ii), both cusps can cancel.** For the diagonal family `H(g) = g σᶻ` and every group
of unitaries both energies equal `-|g| / N`, with a cusp at `0`, and the least cost vanishes for all
`g`. -/
theorem theorem_6_ii_cancellation (G : Subgroup (unitaryGroup (Fin 2) ℂ)) (N : ℕ) (hN : 0 < N) :
    (∀ g, familyEnergy N 0 (pauli 2) g = -|g| / N) ∧
    (∀ g, familyCeiling G N 0 (pauli 2) g = -|g| / N) ∧
    ¬ DifferentiableAt ℝ (familyEnergy N 0 (pauli 2)) 0 ∧
    ∀ g, familyCost G N 0 (pauli 2) g = 0 := by
  have hz : (0 : Matrix (Fin 2) (Fin 2) ℂ).IsHermitian := isHermitian_zero
  have h1 : ∀ g, familyEnergy N 0 (pauli 2) g = -|g| / N := fun g => by
    unfold familyEnergy
    rw [zero_add, minEigenvalue_pauli_z]
  have h2 : ∀ g, familyCost G N 0 (pauli 2) g = 0 := by
    intro g
    have hH := family_isHermitian hz (pauli_isHermitian 2) g
    have hb : BddBelow (Set.range fun U : G => groundCost N (0 + (g : ℂ) • pauli 2) U.1.1) :=
      ⟨0, by
        rintro _ ⟨U, rfl⟩
        exact (lemma_1_i_general hH U.1.2 N).2.2.1⟩
    apply le_antisymm
    · refine (ciInf_le hb 1).trans (le_of_eq ?_)
      have h3 : comparison (rotated 1 (0 + (g : ℂ) • pauli 2)) = 0 + (g : ℂ) • pauli 2 := by
        unfold rotated
        rw [conjTranspose_one, one_mul, mul_one, zero_add]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [comparison, pauli]
      unfold groundCost
      change _ - minEigenvalue (comparison (rotated 1 _)) / _ = 0
      rw [h3, sub_self]
    · exact le_ciInf fun U => (lemma_1_i_general hH U.1.2 N).2.2.1
  refine ⟨h1, fun g => ?_, ?_, h2⟩
  · have h3 := familyCost_eq hz (pauli_isHermitian 2) G N g
    rw [h2, h1] at h3
    linarith
  · intro hd
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    apply not_differentiableAt_abs_zero
    have h3 : (fun g : ℝ => |g|) = fun g => -(N : ℝ) * familyEnergy N 0 (pauli 2) g := by
      funext g
      rw [h1]
      field_simp
    change DifferentiableAt ℝ (fun g : ℝ => |g|) 0
    rw [h3]
    exact hd.const_mul _

end Statements

end SignFloor
