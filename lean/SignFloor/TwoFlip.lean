/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SignFloor.Tensor
public import SignFloor.Spectral

/-!
# Matrix entries that flip two spins
-/

@[expose] public section

open Matrix

namespace SignFloor

noncomputable section

/-- The entry `(h)_{00,11}` of `¼ ∑ M_{μν} σ^μ ⊗ σ^ν`. -/
def flipEqual (M : Matrix (Fin 3) (Fin 3) ℝ) : ℂ :=
  1 / 4 * ((M 0 0 - M 1 1 : ℝ) - Complex.I * (M 0 1 + M 1 0 : ℝ))

/-- The entry `(h)_{01,10}` of `¼ ∑ M_{μν} σ^μ ⊗ σ^ν`. -/
def flipOpposite (M : Matrix (Fin 3) (Fin 3) ℝ) : ℂ :=
  1 / 4 * ((M 0 0 + M 1 1 : ℝ) + Complex.I * (M 0 1 - M 1 0 : ℝ))

variable {V : Type*}

/-- The basis state with the spins at `i` and `j` flipped. -/
def flipPair [DecidableEq V] (i j : V) (s : Config V) : Config V :=
  fun k => if k = i ∨ k = j then s k + 1 else s k

end

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem bond_apply {i j : V} (hij : i ≠ j) (J : Matrix (Fin 3) (Fin 3) ℝ) (s t : Config V) :
    bond i j J s t = if ∀ k, k ≠ i → k ≠ j → s k = t k then
      1 / 4 * ∑ μ, ∑ ν, (J μ ν : ℂ) * (pauli μ (s i) (t i) * pauli ν (s j) (t j)) else 0 := by
  unfold bond spin
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_mul_smul_comm, onSite_mul_onSite hij,
    smul_eq_mul]
  split_ifs
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ν _ => by ring
  · simp

theorem conj_flipEqual (M : Matrix (Fin 3) (Fin 3) ℝ) : (starRingEnd ℂ) (flipEqual M)
    = 1 / 4 * ((M 0 0 - M 1 1 : ℝ) + Complex.I * (M 0 1 + M 1 0 : ℝ)) := by
  unfold flipEqual
  apply Complex.ext <;> simp

theorem conj_flipOpposite (M : Matrix (Fin 3) (Fin 3) ℝ) : (starRingEnd ℂ) (flipOpposite M)
    = 1 / 4 * ((M 0 0 + M 1 1 : ℝ) - Complex.I * (M 0 1 - M 1 0 : ℝ)) := by
  unfold flipOpposite
  apply Complex.ext <;> simp

theorem fin_two_add_one_ne (x : Fin 2) : x ≠ x + 1 := by
  fin_cases x <;> decide

omit [Fintype V] in
theorem flipPair_ne_iff (i j : V) (s : Config V) (k : V) :
    s k ≠ flipPair i j s k ↔ k = i ∨ k = j := by
  unfold flipPair
  split_ifs with h
  · simp [h, fin_two_add_one_ne]
  · simp [h]

theorem bond_flipPair {i j : V} (hij : i ≠ j) (J : Matrix (Fin 3) (Fin 3) ℝ) (s : Config V) :
    ‖bond i j J s (flipPair i j s)‖ =
      if s i = s j then ‖flipEqual J‖ else ‖flipOpposite J‖ := by
  rw [bond_apply hij, ite_eq_left]
  · have h1 : flipPair i j s i = s i + 1 := by simp [flipPair]
    have h2 : flipPair i j s j = s j + 1 := by simp [flipPair]
    rw [h1, h2]
    generalize s i = x
    generalize s j = y
    have c1 : ‖flipEqual J‖ = ‖(starRingEnd ℂ) (flipEqual J)‖ := (Complex.norm_conj _).symm
    have c2 : ‖flipOpposite J‖ = ‖(starRingEnd ℂ) (flipOpposite J)‖ :=
      (Complex.norm_conj _).symm
    fin_cases x <;> fin_cases y
    · simp only [Fin.zero_eta, if_true]
      congr 1
      simp [pauli, Fin.sum_univ_three, flipEqual, -one_div]
      ring
    · simp only [Fin.zero_eta, Fin.mk_one, zero_ne_one, if_false]
      congr 1
      simp [pauli, Fin.sum_univ_three, flipOpposite, -one_div]
      ring
    · simp only [Fin.zero_eta, Fin.mk_one, one_ne_zero, if_false]
      rw [c2, conj_flipOpposite]
      congr 1
      simp [pauli, Fin.sum_univ_three, flipOpposite, -one_div]
      ring
    · simp only [Fin.mk_one, if_true]
      rw [c1, conj_flipEqual]
      congr 1
      simp [pauli, Fin.sum_univ_three, flipEqual, -one_div]
      ring
  · intro k h1 h2
    by_contra h
    rcases (flipPair_ne_iff i j s k).1 h with h | h
    · exact h1 h
    · exact h2 h

/-- A bond contributes nothing to a pair flip on a different pair. -/
theorem bond_eq_zero_of_other {i j i' j' : V} (hij : i ≠ j) (hij' : i' ≠ j')
    (h1 : (i', j') ≠ (i, j)) (h2 : (j', i') ≠ (i, j)) (J : Matrix (Fin 3) (Fin 3) ℝ)
    (s : Config V) : bond i' j' J s (flipPair i j s) = 0 := by
  rw [bond_apply hij', ite_eq_right]
  intro h
  have hi : i = i' ∨ i = j' := by
    by_contra hc
    push Not at hc
    exact (flipPair_ne_iff i j s i).2 (Or.inl rfl) (h i hc.1 hc.2)
  have hj : j = i' ∨ j = j' := by
    by_contra hc
    push Not at hc
    exact (flipPair_ne_iff i j s j).2 (Or.inr rfl) (h j hc.1 hc.2)
  rcases hi with hi | hi <;> rcases hj with hj | hj <;> subst_vars <;> simp_all

/-- Fields contribute nothing to a pair flip. -/
theorem zeeman_flipPair {i j : V} (hij : i ≠ j) (B : V → Fin 3 → ℝ) (s : Config V) :
    zeeman B s (flipPair i j s) = 0 := by
  unfold zeeman spin
  simp only [Matrix.sum_apply, Matrix.smul_apply, onSite_apply]
  refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun μ _ => ?_
  rw [ite_eq_right]
  · simp
  · intro h
    by_cases hl : l = i
    · subst hl
      exact (flipPair_ne_iff l j s j).2 (Or.inr rfl) (h j hij.symm)
    · exact (flipPair_ne_iff i j s i).2 (Or.inl rfl) (h i (Ne.symm hl))

theorem hamiltonian_flipPair (M : SpinModel V) {e : V × V} (he : e ∈ M.edges) (s : Config V) :
    M.hamiltonian s (flipPair e.1 e.2 s) = bond e.1 e.2 (M.J e) s (flipPair e.1 e.2 s) := by
  unfold SpinModel.hamiltonian
  rw [Matrix.add_apply, zeeman_flipPair (M.loopless e he), add_zero, Matrix.sum_apply]
  refine Finset.sum_eq_single_of_mem e he fun f hf hfe => ?_
  refine bond_eq_zero_of_other (M.loopless e he) (M.loopless f hf) hfe ?_ _ s
  intro h
  exact M.simple f hf (h ▸ he)

section Floor

theorem norm_orthogonal {O : Matrix (Fin 3) (Fin 3) ℝ} (hO : O ∈ orthogonalGroup (Fin 3) ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) : ‖toEuclideanLin O v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
    ← LinearMap.comp_apply, ← toLpLin_mul_same]
  have h : Oᴴ * O = 1 := (mem_orthogonalGroup_iff' (Fin 3) ℝ).1 hO
  rw [h, toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq]

theorem block_complex (M : Matrix (Fin 3) (Fin 3) ℝ) (x y : ℝ) :
    ((M 0 0 * x + M 0 1 * y : ℝ) : ℂ) + Complex.I * (M 1 0 * x + M 1 1 * y : ℝ)
      = 2 * ((starRingEnd ℂ) (flipOpposite M) * (x + Complex.I * y)
        + (starRingEnd ℂ) (flipEqual M) * (x - Complex.I * y)) := by
  unfold flipOpposite flipEqual
  apply Complex.ext <;> simp <;> ring

theorem norm_add_I_mul_sq (x y : ℝ) : ‖(x : ℂ) + Complex.I * y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, mul_comm, Complex.normSq_add_mul_I]

/-- The interlacing floor: the two pair-flip moduli of the rotated coupling tensor add up to at
least half of the least singular value. -/
theorem flip_floor (J O₁ O₂ : Matrix (Fin 3) (Fin 3) ℝ) (h₁ : O₁ ∈ orthogonalGroup (Fin 3) ℝ)
    (h₂ : O₂ ∈ orthogonalGroup (Fin 3) ℝ) :
    1 / 2 * sigmaMin J ≤ ‖flipEqual (O₁ᵀ * J * O₂)‖ + ‖flipOpposite (O₁ᵀ * J * O₂)‖ := by
  set M := O₁ᵀ * J * O₂ with hM
  obtain ⟨x, y, hxy, hker⟩ : ∃ x y : ℝ, x ^ 2 + y ^ 2 = 1 ∧ M 2 0 * x + M 2 1 * y = 0 := by
    by_cases h : M 2 0 ^ 2 + M 2 1 ^ 2 = 0
    · have h0 : M 2 0 = 0 := by nlinarith [sq_nonneg (M 2 0), sq_nonneg (M 2 1)]
      exact ⟨1, 0, by norm_num, by rw [h0]; ring⟩
    · have hp : 0 < M 2 0 ^ 2 + M 2 1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
      have hr := Real.sq_sqrt hp.le
      have hr0 := (Real.sqrt_pos.2 hp).ne'
      refine ⟨-M 2 1 / √(M 2 0 ^ 2 + M 2 1 ^ 2), M 2 0 / √(M 2 0 ^ 2 + M 2 1 ^ 2), ?_, ?_⟩
      · rw [div_pow, div_pow, hr, ← add_div, neg_sq, add_comm, div_self h]
      · field_simp
        ring
  let v : EuclideanSpace ℝ (Fin 3) := !₂[x, y, 0]
  have hv : ‖v‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
    simp [v, Fin.sum_univ_three, hxy]
  have hO1 : O₁ᵀ ∈ orthogonalGroup (Fin 3) ℝ := by
    rw [mem_orthogonalGroup_iff, transpose_transpose]
    exact (mem_orthogonalGroup_iff' (Fin 3) ℝ).1 h₁
  have h3 : ‖toEuclideanLin M v‖ = ‖toEuclideanLin J (toEuclideanLin O₂ v)‖ := by
    rw [hM, mul_assoc, toLpLin_mul_same, LinearMap.comp_apply, norm_orthogonal hO1,
      toLpLin_mul_same, LinearMap.comp_apply]
  have h4 := sigmaMin_mul_norm_le J (toEuclideanLin O₂ v)
  rw [norm_orthogonal h₂, hv, mul_one, ← h3] at h4
  have h5 : ‖toEuclideanLin M v‖
      = ‖((M 0 0 * x + M 0 1 * y : ℝ) : ℂ) + Complex.I * (M 1 0 * x + M 1 1 * y : ℝ)‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_add_I_mul_sq,
      EuclideanSpace.norm_sq_eq]
    simp [v, Fin.sum_univ_three, toLpLin_apply, mulVec, dotProduct, hker]
  have h6 : ‖(x : ℂ) + Complex.I * y‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_add_I_mul_sq, hxy, one_pow]
  have h7 : ‖(x : ℂ) - Complex.I * y‖ = 1 := by
    have := norm_add_I_mul_sq x (-y)
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← hxy]
    simpa [sub_eq_add_neg] using this
  rw [h5, block_complex, norm_mul] at h4
  have h8 := norm_add_le ((starRingEnd ℂ) (flipOpposite M) * (x + Complex.I * y))
    ((starRingEnd ℂ) (flipEqual M) * (x - Complex.I * y))
  rw [norm_mul, norm_mul, h6, h7, Complex.norm_conj, Complex.norm_conj, mul_one, mul_one] at h8
  rw [Complex.norm_ofNat] at h4
  linarith

end Floor

end SignFloor
