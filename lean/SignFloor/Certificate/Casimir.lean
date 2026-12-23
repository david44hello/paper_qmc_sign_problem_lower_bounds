/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SignFloor.Certificate.Bound

/-!
# The central sector of a Heisenberg cluster

A sum of Heisenberg bonds commutes with the total spin. So every eigenvalue occurs in the sector in
which `m / 2` of the `m` spins are down.
-/

@[expose] public section

open Matrix

namespace SignFloor.Certificate

variable {m : ℕ}

/-- The sum of one matrix over all sites. -/
noncomputable def totalSite (m : ℕ) (a : Matrix (Fin 2) (Fin 2) ℂ) : Op (Fin m) :=
  ∑ k, onSite k a

/-- The number of spins that are down. -/
def downs (s : Config (Fin m)) : ℕ := ∑ k, (s k : ℕ)

section Exchange

/-- The exchange of the spins `t` and `h`. -/
def exchangeState (t h : Fin m) (s : Config (Fin m)) : Config (Fin m) := s ∘ Equiv.swap t h

theorem exchange_involutive (t h : Fin m) (s : Config (Fin m)) :
    exchangeState t h (exchangeState t h s) = s := by
  funext k
  simp [exchangeState]

/-- A Heisenberg bond is an exchange operator up to a constant. -/
theorem bond_heisenberg {t h : Fin m} (hth : t ≠ h) (j : ℚ) :
    bond t h (xyzCoupling j j j) = ((j : ℂ) / 2) • (Matrix.of fun s s' : Config (Fin m) =>
      if s' = exchangeState t h s then (1 : ℂ) else 0) - ((j : ℂ) / 4) • 1 := by
  ext s s'
  rw [bond_xyz_apply hth, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, of_apply,
    Matrix.one_apply, smul_eq_mul, smul_eq_mul]
  by_cases h1 : s t = s h
  · have h2 : exchangeState t h s = s := by
      funext k
      unfold exchangeState
      rw [Function.comp_apply, Equiv.swap_apply_def]
      split_ifs with h3 h4
      · rw [h3, h1]
      · rw [h4, h1]
      · rfl
    rw [h2]
    simp only [h1, ite_true, eq_comm (a := s)]
    split_ifs <;> ring
  · have h2 : exchangeState t h s = flipTwo t h s := by
      funext k
      unfold exchangeState flipTwo
      rw [Function.comp_apply, Equiv.swap_apply_def]
      have h5 : ∀ a b : Fin 2, a ≠ b → b = a + 1 := by decide
      split_ifs with h3 h4 h6 h7
      · rw [h3]
        exact h5 _ _ h1
      · exact absurd (Or.inl h3) h4
      · rw [h6]
        exact h5 _ _ (Ne.symm h1)
      · exact absurd (Or.inr h6) h7
      · rename_i h8
        rcases h8 with h9 | h9
        · exact absurd h9 h3
        · exact absurd h9 h6
      · rfl
    rw [h2]
    have h3 := flipTwo_ne (t := t) (h := h) s
    by_cases h4 : s' = s
    · subst h4
      simp only [h1, ite_true, ite_false, h3.symm]
      ring
    · simp only [h4, h1, ite_false, Ne.symm h4]
      split_ifs <;> ring

/-- The exchange of two spins commutes with a sum over all sites. -/
theorem totalSite_exchange (t h : Fin m) (a : Matrix (Fin 2) (Fin 2) ℂ) (s s' : Config (Fin m)) :
    totalSite m a (exchangeState t h s) s' = totalSite m a s (exchangeState t h s') := by
  unfold totalSite
  rw [Matrix.sum_apply, Matrix.sum_apply, ← Equiv.sum_comp (Equiv.swap t h)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [onSite_apply, onSite_apply]
  unfold exchangeState
  simp only [Function.comp_apply, Equiv.swap_apply_self]
  have h1 : (∀ j, j ≠ Equiv.swap t h k → s (Equiv.swap t h j) = s' j)
      ↔ ∀ j, j ≠ k → s j = s' (Equiv.swap t h j) := by
    constructor
    · intro h2 j hj
      have h3 := h2 (Equiv.swap t h j) fun h4 => hj ((Equiv.swap t h).injective h4)
      rwa [Equiv.swap_apply_self] at h3
    · intro h2 j hj
      have h3 := h2 (Equiv.swap t h j) fun h4 => hj (by rw [← h4, Equiv.swap_apply_self])
      rwa [Equiv.swap_apply_self] at h3
  simp only [h1]

theorem commute_bond {t h : Fin m} (hth : t ≠ h) (j : ℚ) (a : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (bond t h (xyzCoupling j j j)) (totalSite m a) := by
  rw [bond_heisenberg hth]
  refine Commute.sub_left (Commute.smul_left ?_ _) ((Commute.one_left _).smul_left _)
  ext s s'
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single (exchangeState t h s),
    Finset.sum_eq_single (exchangeState t h s')]
  · simp only [of_apply, exchange_involutive, ite_true, one_mul, mul_one]
    exact totalSite_exchange t h a s s'
  · intro r _ hr
    rw [of_apply, ite_eq_right fun h1 => hr (by rw [h1, exchange_involutive]), mul_zero]
  · simp
  · intro r _ hr
    rw [of_apply, ite_eq_right hr, zero_mul]
  · simp

end Exchange

section Ladder

/-- The matrix that turns a spin down. -/
def turnDown : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

/-- The matrix that turns a spin up. -/
def turnUp : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

theorem onSite_commute' {i k : Fin m} (hik : i ≠ k) (a b : Matrix (Fin 2) (Fin 2) ℂ) :
    onSite i a * onSite k b = onSite k b * onSite i a := by
  unfold onSite
  rw [tensor_mul, tensor_mul]
  congr 1
  funext l
  by_cases h1 : l = i
  · subst h1
    simp [Pi.mulSingle_eq_of_ne hik]
  · simp [Pi.mulSingle_eq_of_ne h1]

theorem onSite_mul_self (i : Fin m) (a b : Matrix (Fin 2) (Fin 2) ℂ) :
    onSite i a * onSite i b = onSite i (a * b) := by
  unfold onSite
  rw [tensor_mul]
  congr 1
  funext l
  by_cases h1 : l = i
  · subst h1
    simp
  · simp [Pi.mulSingle_eq_of_ne h1]

/-- The commutator of the two ladder operators. -/
theorem ladder_commutator : totalSite m turnUp * totalSite m turnDown
    = totalSite m turnDown * totalSite m turnUp + totalSite m (pauli 2) := by
  unfold totalSite
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _
      (Finset.mem_univ i)]
  have h1 : onSite i turnUp * onSite i turnDown
      = onSite i turnDown * onSite i turnUp + onSite i (pauli 2) := by
    rw [onSite_mul_self, onSite_mul_self]
    change onSiteLin i _ = onSiteLin i _ + onSiteLin i _
    rw [← map_add]
    congr 1
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [turnUp, turnDown, pauli, Matrix.mul_apply, Fin.sum_univ_two]
  rw [h1, Finset.sum_congr rfl fun k hk =>
    onSite_commute' (Finset.ne_of_mem_erase hk) turnUp turnDown]
  abel

theorem totalSite_pauli : totalSite m (pauli 2)
    = diagonal fun s : Config (Fin m) => (m : ℂ) - 2 * (downs s : ℂ) := by
  ext s s'
  unfold totalSite
  rw [Matrix.sum_apply, diagonal_apply]
  have h1 : ∀ k, onSite k (pauli 2) s s' = if s = s' then 1 - 2 * ((s k : ℕ) : ℂ) else 0 := by
    intro k
    rw [onSite_apply]
    by_cases h2 : s = s'
    · subst h2
      rw [ite_eq_left fun _ _ => rfl, ite_eq_left rfl]
      generalize s k = a
      fin_cases a <;> simp [pauli] <;> norm_num
    · rw [ite_eq_right h2]
      split_ifs with h3
      · have h4 : s k ≠ s' k := fun h5 => h2 (funext fun j => by
          by_cases hj : j = k
          · rw [hj, h5]
          · exact h3 j hj)
        generalize s k = a at h4 ⊢
        generalize s' k = b at h4 ⊢
        fin_cases a <;> fin_cases b <;> simp [pauli] at h4 ⊢
      · rfl
  simp only [h1]
  split_ifs
  · unfold downs
    push_cast
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
    simp
  · simp

theorem turnDown_conjTranspose : (totalSite m turnDown)ᴴ = totalSite m turnUp := by
  unfold totalSite
  rw [conjTranspose_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold onSite
  rw [tensor_conjTranspose]
  congr 1
  funext l
  by_cases h1 : l = k
  · subst h1
    simp only [Pi.mulSingle_eq_same]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [turnUp, turnDown]
  · simp [Pi.mulSingle_eq_of_ne h1]

/-- The squared length of a vector. -/
noncomputable def lengthSq (ψ : Config (Fin m) → ℂ) : ℝ := ∑ s, ‖ψ s‖ ^ 2

theorem lengthSq_eq (ψ : Config (Fin m) → ℂ) : ((lengthSq ψ : ℝ) : ℂ) = star ψ ⬝ᵥ ψ := by
  unfold lengthSq dotProduct
  push_cast
  exact Finset.sum_congr rfl fun s _ => by
    rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']

theorem lengthSq_nonneg (ψ : Config (Fin m) → ℂ) : 0 ≤ lengthSq ψ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem lengthSq_pos {ψ : Config (Fin m) → ℂ} (h : ψ ≠ 0) : 0 < lengthSq ψ := by
  obtain ⟨s, hs⟩ := Function.ne_iff.1 h
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨s, Finset.mem_univ s, by
    have := norm_pos_iff.2 hs
    positivity⟩

/-- The lengths of the two images of a vector under the ladder operators. -/
theorem ladder_length (ψ : Config (Fin m) → ℂ) :
    lengthSq (totalSite m turnDown *ᵥ ψ) = lengthSq (totalSite m turnUp *ᵥ ψ)
      + ∑ s, ((m : ℝ) - 2 * downs s) * ‖ψ s‖ ^ 2 := by
  have h1 : (totalSite m turnUp)ᴴ = totalSite m turnDown := by
    rw [← turnDown_conjTranspose, conjTranspose_conjTranspose]
  have h2 : ∀ A : Op (Fin m), star (A *ᵥ ψ) ⬝ᵥ (A *ᵥ ψ) = star ψ ⬝ᵥ (Aᴴ * A) *ᵥ ψ := fun A => by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
  have h3 : ((lengthSq (totalSite m turnDown *ᵥ ψ) : ℝ) : ℂ)
      = ((lengthSq (totalSite m turnUp *ᵥ ψ) : ℝ) : ℂ)
        + ((∑ s, ((m : ℝ) - 2 * downs s) * ‖ψ s‖ ^ 2 : ℝ) : ℂ) := by
    rw [lengthSq_eq, lengthSq_eq, h2, h2, turnDown_conjTranspose, h1, ladder_commutator,
      Matrix.add_mulVec, dotProduct_add, totalSite_pauli]
    congr 1
    unfold dotProduct
    push_cast
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mulVec_diagonal, Pi.star_apply, Complex.star_def, mul_left_comm, Complex.conj_mul']
  exact_mod_cast h3

/-- The ladder operators change the number of down spins by one. -/
theorem downs_of_turnDown {s s' : Config (Fin m)} (h : totalSite m turnDown s s' ≠ 0) :
    downs s = downs s' + 1 := by
  unfold totalSite at h
  rw [Matrix.sum_apply] at h
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [onSite_apply] at hk
  split_ifs at hk with h1
  · unfold downs
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      ← Finset.add_sum_erase _ (fun k => (s' k : ℕ)) (Finset.mem_univ k),
      Finset.sum_congr rfl fun j hj => by rw [h1 j (Finset.ne_of_mem_erase hj)]]
    generalize s k = a at hk ⊢
    generalize s' k = b at hk ⊢
    fin_cases a <;> fin_cases b <;> simp [turnDown] at hk ⊢
    omega
  · exact absurd rfl hk

theorem downs_of_turnUp {s s' : Config (Fin m)} (h : totalSite m turnUp s s' ≠ 0) :
    downs s' = downs s + 1 := by
  refine downs_of_turnDown fun h1 => h ?_
  rw [← turnDown_conjTranspose, conjTranspose_apply, h1, star_zero]

end Ladder

section Central

/-- An eigenvector with `k` spins down. -/
def IsSectorVector (H : Op (Fin m)) (lam : ℝ) (k : ℕ) (ψ : Config (Fin m) → ℂ) : Prop :=
  ψ ≠ 0 ∧ H *ᵥ ψ = (lam : ℂ) • ψ ∧ ∀ s, ψ s ≠ 0 → downs s = k

theorem eigen_of_commute {H A : Op (Fin m)} (h : Commute H A) {lam : ℝ} {ψ : Config (Fin m) → ℂ}
    (hψ : H *ᵥ ψ = (lam : ℂ) • ψ) : H *ᵥ (A *ᵥ ψ) = (lam : ℂ) • (A *ᵥ ψ) := by
  rw [mulVec_mulVec, h.eq, ← mulVec_mulVec, hψ, mulVec_smul]

theorem exists_step_down {H : Op (Fin m)} (h : Commute H (totalSite m turnDown)) {lam : ℝ} {k : ℕ}
    (hk : 2 * k < m) {ψ : Config (Fin m) → ℂ} (hψ : IsSectorVector H lam k ψ) :
    ∃ χ, IsSectorVector H lam (k + 1) χ := by
  refine ⟨totalSite m turnDown *ᵥ ψ, fun h1 => ?_, eigen_of_commute h hψ.2.1, fun s hs => ?_⟩
  · have h2 := ladder_length ψ
    have h3 : ∑ s, ((m : ℝ) - 2 * downs s) * ‖ψ s‖ ^ 2 = ((m : ℝ) - 2 * k) * lengthSq ψ := by
      unfold lengthSq
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases h4 : ψ s = 0
      · simp [h4]
      · rw [hψ.2.2 s h4]
    have h4 : lengthSq (totalSite m turnDown *ᵥ ψ) = 0 := by
      rw [h1]
      simp [lengthSq]
    have h5 := lengthSq_nonneg (totalSite m turnUp *ᵥ ψ)
    have h6 : (0 : ℝ) < (m : ℝ) - 2 * k := by
      have : (2 * k : ℝ) < m := by exact_mod_cast hk
      linarith
    have h7 := mul_pos h6 (lengthSq_pos hψ.1)
    rw [h4, h3] at h2
    linarith
  · obtain ⟨r, -, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    rw [downs_of_turnDown (left_ne_zero_of_mul hr), hψ.2.2 r (right_ne_zero_of_mul hr)]

theorem exists_step_up {H : Op (Fin m)} (h : Commute H (totalSite m turnUp)) {lam : ℝ} {k : ℕ}
    (hk : m < 2 * (k + 1)) {ψ : Config (Fin m) → ℂ} (hψ : IsSectorVector H lam (k + 1) ψ) :
    ∃ χ, IsSectorVector H lam k χ := by
  refine ⟨totalSite m turnUp *ᵥ ψ, fun h1 => ?_, eigen_of_commute h hψ.2.1, fun s hs => ?_⟩
  · have h2 := ladder_length ψ
    have h3 : ∑ s, ((m : ℝ) - 2 * downs s) * ‖ψ s‖ ^ 2
        = ((m : ℝ) - 2 * (k + 1)) * lengthSq ψ := by
      unfold lengthSq
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases h4 : ψ s = 0
      · simp [h4]
      · rw [hψ.2.2 s h4]
        push_cast
        ring
    have h4 : lengthSq (totalSite m turnUp *ᵥ ψ) = 0 := by
      rw [h1]
      simp [lengthSq]
    have h5 := lengthSq_nonneg (totalSite m turnDown *ᵥ ψ)
    have h6 : (m : ℝ) - 2 * (k + 1) < 0 := by
      have : (m : ℝ) < 2 * (k + 1) := by exact_mod_cast hk
      linarith
    have h7 := mul_neg_of_neg_of_pos h6 (lengthSq_pos hψ.1)
    rw [h4, h3] at h2
    linarith
  · obtain ⟨r, -, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    have h1 := downs_of_turnUp (left_ne_zero_of_mul hr)
    have h2 := hψ.2.2 r (right_ne_zero_of_mul hr)
    omega

/-- An eigenvector of a matrix that commutes with all sums over the sites gives an eigenvector with
`m / 2` spins down. -/
theorem exists_central {H : Op (Fin m)} (h : ∀ a, Commute H (totalSite m a)) {lam : ℝ}
    {φ : Config (Fin m) → ℂ} (h0 : φ ≠ 0) (h1 : H *ᵥ φ = (lam : ℂ) • φ) :
    ∃ ψ, IsSectorVector H lam (m / 2) ψ := by
  have hH : ∀ s s', H s s' ≠ 0 → downs s = downs s' := by
    intro s s' hs
    have h2 := congrFun (congrFun (h (pauli 2)).eq s) s'
    rw [totalSite_pauli, mul_diagonal, diagonal_mul, mul_comm] at h2
    have h3 := mul_right_cancel₀ hs h2
    have h4 : (downs s' : ℂ) = downs s := by linear_combination -h3 / 2
    exact_mod_cast h4.symm
  obtain ⟨s, hs⟩ := Function.ne_iff.1 h0
  have start : IsSectorVector H lam (downs s) fun r => if downs r = downs s then φ r else 0 := by
    refine ⟨Function.ne_iff.2 ⟨s, by simpa using hs⟩, ?_, fun r hr => ?_⟩
    · funext r
      have h2 := congrFun h1 r
      unfold mulVec dotProduct at h2 ⊢
      rw [Pi.smul_apply, smul_eq_mul] at h2 ⊢
      by_cases h3 : downs r = downs s
      · rw [ite_eq_left h3, ← h2]
        refine Finset.sum_congr rfl fun q _ => ?_
        beta_reduce
        by_cases h4 : H r q = 0
        · rw [h4, zero_mul, zero_mul]
        · rw [ite_eq_left ((hH r q h4).symm.trans h3)]
      · rw [ite_eq_right h3, mul_zero]
        refine Finset.sum_eq_zero fun q _ => ?_
        beta_reduce
        by_cases h4 : H r q = 0
        · rw [h4, zero_mul]
        · rw [ite_eq_right fun h5 => h3 ((hH r q h4).trans h5), mul_zero]
    · by_contra h2
      exact hr (ite_eq_right h2)
  have low : ∀ n k, k + n = m / 2 → (∃ ψ, IsSectorVector H lam k ψ) →
      ∃ ψ, IsSectorVector H lam (m / 2) ψ := by
    intro n
    induction n with
    | zero =>
      intro k hk h2
      rw [← hk, add_zero]
      exact h2
    | succ n ih =>
      rintro k hk ⟨ψ, h2⟩
      exact ih (k + 1) (by omega) (exists_step_down (h _) (by omega) h2)
  have high : ∀ n, (∃ ψ, IsSectorVector H lam (m / 2 + n) ψ) →
      ∃ ψ, IsSectorVector H lam (m / 2) ψ := by
    intro n
    induction n with
    | zero => exact fun h2 => h2
    | succ n ih =>
      rintro ⟨ψ, h2⟩
      exact ih (exists_step_up (h _) (by omega) h2)
  rcases le_total (downs s) (m / 2) with h2 | h2
  · exact low (m / 2 - downs s) (downs s) (by omega) ⟨_, start⟩
  · refine high (downs s - m / 2) ⟨fun r => if downs r = downs s then φ r else 0, ?_⟩
    rw [Nat.add_sub_cancel' h2]
    exact start

/-- For a matrix that commutes with the total spin the least eigenvalue is bounded by the quadratic
form on the vectors with `m / 2` spins down. -/
theorem le_minEigenvalue_central {H : Op (Fin m)} (hH : H.IsHermitian)
    (h : ∀ a, Commute H (totalSite m a)) {e : ℝ}
    (he : ∀ ψ : Config (Fin m) → ℂ, (∀ s, ψ s ≠ 0 → downs s = m / 2) →
      e * lengthSq ψ ≤ (star ψ ⬝ᵥ H *ᵥ ψ).re) : e ≤ minEigenvalue H := by
  obtain ⟨i, hi, -⟩ := exists_ground hH
  have h1 := hH.mulVec_eigenvectorBasis i
  have h0 : (⇑(hH.eigenvectorBasis i) : Config (Fin m) → ℂ) ≠ 0 := fun h2 => by
    have h3 := hH.eigenvectorBasis.orthonormal.ne_zero i
    exact h3 (by ext s; exact congrFun h2 s)
  obtain ⟨ψ, h2, h3, h4⟩ := exists_central (lam := hH.eigenvalues i) h h0 (by
    rw [h1]
    rfl)
  have h5 := he ψ h4
  rw [h3, dotProduct_smul, ← lengthSq_eq, smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    at h5
  rw [hi]
  exact le_of_mul_le_mul_right h5 (lengthSq_pos h2)

end Central

end SignFloor.Certificate
