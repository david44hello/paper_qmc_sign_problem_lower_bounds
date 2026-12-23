/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SignFloor.Cluster.OrthogonalDimers
public import SignFloor.Cluster.FourierSpectrum

/-!
# Two dimers coupled through their total spins
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace SignFloor

section OnDimer

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- The two-spin operator `X` acting on the dimer `m`, and the identity on every other dimer. -/
def onDimer (m : D) (X : Op (Fin 2)) : Op (D × Fin 2) := dimerTensor (Pi.mulSingle m X)

theorem onDimer_apply (m : D) (X : Op (Fin 2)) (s t : Config (D × Fin 2)) :
    onDimer m X s t = if ∀ m', m' ≠ m → dimerState s m' = dimerState t m'
      then X (dimerState s m) (dimerState t m) else 0 := by
  unfold onDimer dimerTensor
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m), Pi.mulSingle_eq_same]
  have h : ∀ k ∈ Finset.univ.erase m,
      (Pi.mulSingle m X : D → Op (Fin 2)) k (dimerState s k) (dimerState t k)
        = if dimerState s k = dimerState t k then 1 else 0 := by
    intro k hk
    rw [Pi.mulSingle_eq_of_ne (Finset.ne_of_mem_erase hk), Matrix.one_apply]
  rw [Finset.prod_congr rfl h, Finset.prod_ite_zero]
  simp

/-- `onDimer m` as a linear map. -/
def onDimerLin (m : D) : Op (Fin 2) →ₗ[ℂ] Op (D × Fin 2) where
  toFun := onDimer m
  map_add' X Y := by
    ext s t
    simp only [onDimer_apply, Matrix.add_apply]
    split_ifs <;> simp
  map_smul' c X := by
    ext s t
    simp only [onDimer_apply, Matrix.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

theorem onDimer_mul_same (m : D) (X Y : Op (Fin 2)) :
    onDimer m X * onDimer m Y = onDimer m (X * Y) := by
  unfold onDimer
  rw [dimerTensor_mul]
  congr 1
  funext k
  by_cases hk : k = m
  · subst hk
    simp
  · simp [Pi.mulSingle_eq_of_ne hk]

theorem onSite_eq_onDimer (m : D) (i : Fin 2) (x : Matrix (Fin 2) (Fin 2) ℂ) :
    onSite (m, i) x = onDimer m (onSite i x) := by
  ext s t
  rw [onSite_apply, onDimer_apply, onSite_apply]
  by_cases h : ∀ k, k ≠ (m, i) → s k = t k
  · have h1 : ∀ m', m' ≠ m → dimerState s m' = dimerState t m' := fun m' hm' =>
      funext fun j => h (m', j) fun hc => hm' (Prod.ext_iff.1 hc).1
    have h2 : ∀ k, k ≠ i → dimerState s m k = dimerState t m k := fun k hk =>
      h (m, k) fun hc => hk (Prod.ext_iff.1 hc).2
    rw [ite_eq_left h, ite_eq_left h1, ite_eq_left h2]
    rfl
  · rw [ite_eq_right h]
    split_ifs with h1 h2
    · refine absurd (fun k hk => ?_) h
      by_cases hm : k.1 = m
      · have h3 : k.2 ≠ i := fun hc => hk (Prod.ext hm hc)
        have h4 := h2 k.2 h3
        unfold dimerState at h4
        rwa [← hm] at h4
      · exact congrFun (h1 k.1 hm) k.2
    · rfl
    · rfl

theorem spin_eq_onDimer (m : D) (i : Fin 2) (μ : Fin 3) :
    spin (m, i) μ = onDimer m (spin i μ) := by
  unfold spin
  rw [onSite_eq_onDimer]
  exact (map_smul (onDimerLin m) _ _).symm

theorem exchange_eq_onDimer (m : D) :
    exchange (m, 0) (m, 1) = onDimer m (exchange 0 1) := by
  unfold exchange
  simp only [spin_eq_onDimer, onDimer_mul_same]
  exact (map_sum (onDimerLin m) _ _).symm

theorem dimerSpin_eq_onDimer (m : D) (μ : Fin 3) :
    dimerSpin m μ = onDimer m (spin 0 μ + spin 1 μ) := by
  unfold dimerSpin
  rw [spin_eq_onDimer, spin_eq_onDimer]
  exact (map_add (onDimerLin m) _ _).symm

theorem rotated_onDimer (m : D) (X : Op (Fin 2)) :
    rotated (stTotal D) (onDimer m X) = onDimer m (rotated stBasis X) := by
  unfold rotated onDimer stTotal
  rw [dimerTensor_conjTranspose, dimerTensor_mul, dimerTensor_mul]
  congr 1
  funext k
  by_cases hk : k = m
  · subst hk
    simp
  · rw [Pi.mulSingle_eq_of_ne hk, Pi.mulSingle_eq_of_ne hk, mul_one]
    exact mem_unitaryGroup_iff'.1 stBasis_unitary

theorem onDimer_two (X Y : Op (Fin 2)) (s t : Config (Fin 2 × Fin 2)) :
    (onDimer (0 : Fin 2) X * onDimer (1 : Fin 2) Y) s t
      = X (dimerState s 0) (dimerState t 0) * Y (dimerState s 1) (dimerState t 1) := by
  unfold onDimer
  rw [dimerTensor_mul]
  unfold dimerTensor
  rw [Fin.prod_univ_two]
  simp

end OnDimer

section SpinOne

/-- The raising operator `S⁺` of the total spin in the singlet-triplet basis. -/
noncomputable def stRaising : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, 0; 0, 0, √2, 0; 0, 0, 0, √2; 0, 0, 0, 0]

/-- The magnetic quantum number in the singlet-triplet basis. -/
def stMagnetic : Fin 4 → ℝ := ![0, 1, 0, -1]

/-- The energy of `S₁ · S₂` in the singlet-triplet basis. -/
noncomputable def stEnergy : Fin 4 → ℝ := ![-(3 / 4), 1 / 4, 1 / 4, 1 / 4]

theorem sqrt_two_inv_eq : ((√2 : ℝ) : ℂ)⁻¹ = ((√2 : ℝ) : ℂ) / 2 := by
  have h : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have h0 : ((√2 : ℝ) : ℂ) ≠ 0 := by simp
  field_simp
  rw [sq, h]

/-- The total spin of a dimer in the singlet-triplet basis. -/
theorem rotated_total_spin (μ : Fin 3) : rotated stBasis (spin 0 μ + spin 1 μ)
    = pairOp (![(1 / 2 : ℂ) • (stRaising + stRaisingᵀ).map Complex.ofReal,
        (-Complex.I / 2 : ℂ) • (stRaising - stRaisingᵀ).map Complex.ofReal,
        diagonal fun i => (stMagnetic i : ℂ)] μ) := by
  have hr := sqrt_two_inv_eq
  have h : spin (0 : Fin 2) μ + spin 1 μ
      = pairOp ((1 / 2 : ℂ) • (siteFour 0 (pauli μ) + siteFour 1 (pauli μ))) := by
    unfold spin
    rw [onSite_eq_pairOp, onSite_eq_pairOp, ← smul_add]
    rfl
  rw [h]
  unfold stBasis
  rw [rotated_pairOp]
  congr 1
  have hc : (starRingEnd ℂ) ((√2 : ℝ) : ℂ) = ((√2 : ℝ) : ℂ) := Complex.conj_ofReal _
  have h2 : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hI := Complex.I_mul_I
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  simp only [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply, RCLike.star_def]
  fin_cases μ <;> fin_cases i <;> fin_cases j <;>
    simp [siteFour, pauli, stMatrix, stRaising, stMagnetic, hr, hc] <;> grind

theorem rotated_exchange : rotated stBasis (exchange 0 1)
    = pairOp (diagonal fun i => (stEnergy i : ℂ)) := by
  have hr := sqrt_two_inv_eq
  have h : exchange (0 : Fin 2) 1
      = pairOp !![1 / 4, 0, 0, 0; 0, -(1 / 4), 1 / 2, 0; 0, 1 / 2, -(1 / 4), 0;
        0, 0, 0, 1 / 4] := by
    refine eq_pairOp fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [ofPairIndex, exchange_apply] <;> norm_num
  rw [h]
  unfold stBasis
  rw [rotated_pairOp]
  congr 1
  have hc : (starRingEnd ℂ) ((√2 : ℝ) : ℂ) = ((√2 : ℝ) : ℂ) := Complex.conj_ofReal _
  have h2 : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  simp only [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply, RCLike.star_def]
  fin_cases i <;> fin_cases j <;> simp [stMatrix, stEnergy, hr, hc] <;> grind

end SpinOne

section TwoDimers

/-- The two coupled dimers `J_d (S₁ · S₂ + S₃ · S₄) + J' (S₁ + S₂) · (S₃ + S₄)`. -/
noncomputable def twoDimers (Jd J' : ℝ) : Op (Fin 2 × Fin 2) :=
  (Jd : ℂ) • (exchange (0, 0) (0, 1) + exchange (1, 0) (1, 1))
    + (J' : ℂ) • ∑ μ, dimerSpin 0 μ * dimerSpin 1 μ

/-- Two coupled dimers are a special case of the dimer Hamiltonian, with two bonds from the total
spin of the first dimer to the sites of the second one. -/
theorem twoDimers_eq (Jd J' : ℝ) : twoDimers Jd J'
    = dimerHamiltonian Jd (fun _ : Fin 2 => J') (fun _ => 0) fun k => (1, k) := by
  unfold twoDimers dimerHamiltonian
  rw [Fin.sum_univ_two, Fin.sum_univ_two, ← smul_add, ← Finset.sum_add_distrib]
  congr 2
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← mul_add]
  rfl

theorem twoDimers_isHermitian (Jd J' : ℝ) : (twoDimers Jd J').IsHermitian := by
  rw [twoDimers_eq]
  exact dimerHamiltonian_isHermitian _ _ _ _ fun _ => by simp

/-- The entries of two coupled dimers in the singlet-triplet basis. -/
theorem rotated_twoDimers_apply (Jd J' : ℝ) (s t : Config (Fin 2 × Fin 2)) :
    let i := pairIndex (dimerState s 0)
    let j := pairIndex (dimerState t 0)
    let i' := pairIndex (dimerState s 1)
    let j' := pairIndex (dimerState t 1)
    rotated (stTotal (Fin 2)) (twoDimers Jd J') s t
      = ((Jd * (if i = j ∧ i' = j' then stEnergy i + stEnergy i' else 0)
        + J' * ((stRaising i j * stRaising j' i' + stRaising j i * stRaising i' j') / 2
          + if i = j ∧ i' = j' then stMagnetic i * stMagnetic i' else 0) : ℝ) : ℂ) := by
  intro i j i' j'
  have e0 : onDimer (0 : Fin 2) (rotated stBasis (exchange 0 1))
      = onDimer 0 (rotated stBasis (exchange 0 1)) * onDimer 1 1 := by
    rw [show onDimer (1 : Fin 2) (1 : Op (Fin 2)) = 1 by
      unfold onDimer
      rw [Pi.mulSingle_one]
      exact dimerTensor_one, mul_one]
  have e1 : onDimer (1 : Fin 2) (rotated stBasis (exchange 0 1))
      = onDimer 0 1 * onDimer 1 (rotated stBasis (exchange 0 1)) := by
    rw [show onDimer (0 : Fin 2) (1 : Op (Fin 2)) = 1 by
      unfold onDimer
      rw [Pi.mulSingle_one]
      exact dimerTensor_one, one_mul]
  unfold twoDimers
  rw [rotated_add, rotated_smul, rotated_smul, rotated_add, rotated_sum, exchange_eq_onDimer,
    exchange_eq_onDimer, rotated_onDimer, rotated_onDimer, e0, e1]
  simp only [dimerSpin_eq_onDimer, rotated_mul stTotal_unitary, rotated_onDimer]
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply]
  simp only [onDimer_two, rotated_total_spin, rotated_exchange, Fin.sum_univ_three]
  rw [← pairOp_one]
  have hp : ∀ (M : Matrix (Fin 4) (Fin 4) ℂ) (u v : Config (Fin 2)),
      pairOp M u v = M (pairIndex u) (pairIndex v) := fun _ _ _ => rfl
  simp only [hp]
  change (Jd : ℂ) • (diagonal (fun i => (stEnergy i : ℂ)) i j * (1 : Matrix _ _ ℂ) i' j'
    + (1 : Matrix _ _ ℂ) i j * diagonal (fun i => (stEnergy i : ℂ)) i' j') + (J' : ℂ) • _ = _
  have hI := Complex.I_mul_I
  simp only [cons_val_zero, cons_val_one, cons_val, Matrix.smul_apply, Matrix.map_apply,
    Matrix.add_apply, Matrix.sub_apply, transpose_apply, smul_eq_mul, diagonal_apply,
    Matrix.one_apply]
  change _ + (J' : ℂ) * (1 / 2 * ((stRaising i j + stRaising j i : ℝ) : ℂ)
      * (1 / 2 * ((stRaising i' j' + stRaising j' i' : ℝ) : ℂ))
    + -Complex.I / 2 * ((stRaising i j - stRaising j i : ℝ) : ℂ)
      * (-Complex.I / 2 * ((stRaising i' j' - stRaising j' i' : ℝ) : ℂ))
    + (if i = j then (stMagnetic i : ℂ) else 0) * (if i' = j' then (stMagnetic i' : ℂ) else 0)) = _
  by_cases h1 : i = j <;> by_cases h2 : i' = j' <;>
    simp only [h1, h2, ite_true, ite_false, and_self, and_true, and_false] <;>
    push_cast <;> first | ring1 | linear_combination (J' : ℂ) / 4 *
      ((stRaising i j : ℂ) - stRaising j i)
      * ((stRaising i' j' : ℂ) - stRaising j' i') * hI

/-- The sign `-1` of the triplet state `(|01⟩ + |10⟩)/√2`. -/
def stSign : Fin 4 → ℝ := ![1, 1, -1, 1]

theorem stSign_sq (i : Fin 4) : stSign i * stSign i = 1 := by
  fin_cases i <;> simp [stSign]

theorem stSign_raising (i j : Fin 4) :
    stSign i * stSign j * stRaising i j = -stRaising i j := by
  fin_cases i <;> fin_cases j <;> simp [stSign, stRaising]

theorem stRaising_nonneg (i j : Fin 4) : 0 ≤ stRaising i j := by
  fin_cases i <;> fin_cases j <;> simp [stRaising]

/-- The diagonal signs of two dimers. -/
def pairSign (s : Config (Fin 2 × Fin 2)) : ℝ := stSign (pairIndex (dimerState s 0))

/-- For `J' ≥ 0` a diagonal matrix of signs turns two coupled dimers in the singlet-triplet basis
into their comparison matrix. -/
theorem twoDimers_comparison (Jd : ℝ) {J' : ℝ} (hJ : 0 ≤ J') :
    comparison (rotated (stTotal (Fin 2)) (twoDimers Jd J'))
      = diagonal (fun s => (pairSign s : ℂ)) * rotated (stTotal (Fin 2)) (twoDimers Jd J')
        * diagonal fun s => (pairSign s : ℂ) := by
  ext s t
  rw [mul_diagonal, diagonal_mul]
  unfold comparison
  by_cases hst : s = t
  · subst hst
    rw [ite_eq_left rfl]
    have h : (pairSign s : ℂ) * pairSign s = 1 := by
      rw [← Complex.ofReal_mul]
      unfold pairSign
      rw [stSign_sq, Complex.ofReal_one]
    linear_combination (-(rotated (stTotal (Fin 2)) (twoDimers Jd J') s s)) * h
  · rw [ite_eq_right hst, rotated_twoDimers_apply]
    unfold pairSign
    have hne : ¬ (pairIndex (dimerState s 0) = pairIndex (dimerState t 0) ∧
        pairIndex (dimerState s 1) = pairIndex (dimerState t 1)) := by
      rintro ⟨h0, h1⟩
      have hi : Function.Injective pairIndex := pairEquiv.injective
      have k0 := hi h0
      have k1 := hi h1
      refine hst (funext fun x => ?_)
      obtain ⟨m, i⟩ := x
      fin_cases m
      · exact congrFun k0 i
      · exact congrFun k1 i
    generalize pairIndex (dimerState s 0) = i at *
    generalize pairIndex (dimerState t 0) = j at *
    generalize pairIndex (dimerState s 1) = i' at *
    generalize pairIndex (dimerState t 1) = j' at *
    simp only [hne, ite_false, mul_zero, zero_add, add_zero]
    have r1 := stSign_raising i j
    have r2 := stSign_raising j i
    have n0 : 0 ≤ J' * ((stRaising i j * stRaising j' i' + stRaising j i * stRaising i' j') / 2) :=
      mul_nonneg hJ (div_nonneg (add_nonneg (mul_nonneg (stRaising_nonneg _ _)
        (stRaising_nonneg _ _)) (mul_nonneg (stRaising_nonneg _ _) (stRaising_nonneg _ _)))
        (by norm_num))
    rw [Complex.norm_real, Real.norm_of_nonneg n0, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_neg]
    congr 1
    linear_combination -(J' / 2 * stRaising j' i') * r1 - (J' / 2 * stRaising i' j') * r2

theorem pairSign_unitary : (diagonal fun s => (pairSign s : ℂ))
    ∈ unitaryGroup (Config (Fin 2 × Fin 2)) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
    ← diagonal_one]
  congr 1
  funext s
  rw [Pi.star_apply, RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
  unfold pairSign
  rw [stSign_sq, Complex.ofReal_one]

/-- The state of two dimers with given positions in the singlet-triplet basis. -/
def pairConfig (i j : Fin 4) : Config (Fin 2 × Fin 2) := fun x => ofPairIndex (![i, j] x.1) x.2

/-- The singlet of the two triplet spins gives the upper bound `J_d/2 - 2J'` of the ground
energy. -/
theorem twoDimers_energy_le (Jd J' : ℝ) : minEigenvalue (twoDimers Jd J') ≤ Jd / 2 - 2 * J' := by
  have hH := rotated_isHermitian (stTotal (Fin 2)) (twoDimers_isHermitian Jd J')
  rw [← minEigenvalue_rotated stTotal_unitary]
  set R := rotated (stTotal (Fin 2)) (twoDimers Jd J') with hR
  let φ : Config (Fin 2 × Fin 2) → ℂ :=
    Pi.single (pairConfig 1 3) 1 + Pi.single (pairConfig 3 1) 1 - Pi.single (pairConfig 2 2) 1
  have h := minEigenvalue_le hH φ
  have hp : ∀ i j : Fin 4, pairIndex (dimerState (pairConfig i j) 0) = i ∧
      pairIndex (dimerState (pairConfig i j) 1) = j := by decide
  have hs2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have e : ∀ i j i' j' : Fin 4, R (pairConfig i i') (pairConfig j j')
      = ((Jd * (if i = j ∧ i' = j' then stEnergy i + stEnergy i' else 0)
        + J' * ((stRaising i j * stRaising j' i' + stRaising j i * stRaising i' j') / 2
          + if i = j ∧ i' = j' then stMagnetic i * stMagnetic i' else 0) : ℝ) : ℂ) := by
    intro i j i' j'
    have h1 := rotated_twoDimers_apply Jd J' (pairConfig i i') (pairConfig j j')
    simp only [(hp _ _).1, (hp _ _).2] at h1
    exact h1
  have n1 : pairConfig 1 3 ≠ pairConfig 3 1 := by decide
  have n2 : pairConfig 1 3 ≠ pairConfig 2 2 := by decide
  have n3 : pairConfig 3 1 ≠ pairConfig 2 2 := by decide
  have hn : ∑ a, ‖φ a‖ ^ 2 = 3 := by
    apply Complex.ofReal_injective
    rw [sum_norm_sq]
    simp only [φ, star_add, star_sub, dotProduct_add,
      dotProduct_sub, dotProduct_single_one]
    simp [n1, n2, n3, n1.symm, n2.symm, n3.symm]
    norm_num
  have hf : star φ ⬝ᵥ R *ᵥ φ = ((3 * (Jd / 2 - 2 * J') : ℝ) : ℂ) := by
    have hst : ∀ i : Config (Fin 2 × Fin 2), star (Pi.single i 1 : Config (Fin 2 × Fin 2) → ℂ)
        = Pi.single i 1 := fun i => by
      rw [← Pi.single_star, star_one]
    simp only [φ, star_add, star_sub, hst, mulVec_add, mulVec_sub, mulVec_single_one,
      add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub, single_one_dotProduct,
      Matrix.col_apply, e, ← Complex.ofReal_add, ← Complex.ofReal_sub]
    congr 1
    simp [stRaising, stMagnetic, stEnergy, hs2]
    ring
  rw [hn, hf, Complex.ofReal_re] at h
  linarith

end TwoDimers

end SignFloor
