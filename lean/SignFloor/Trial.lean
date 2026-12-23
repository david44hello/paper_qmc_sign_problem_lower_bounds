/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SignFloor.Ceiling
public import SignFloor.Gibbs

/-!
# The positive product state and the finite-temperature ceiling
-/

@[expose] public section

open Matrix

namespace SignFloor

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The eigenvalues `(1 ± p) / 2` of the one-site trial state. -/
noncomputable def siteWeight (p : ℝ) : Fin 2 → ℝ := ![(1 + p) / 2, (1 - p) / 2]

/-- The eigenvalues of the product trial state. -/
noncomputable def weight (p : ℝ) (s : Config V) : ℝ := ∏ i, siteWeight p (s i)

/-- The Hadamard matrix, whose columns are the eigenvectors of `σˣ`. -/
noncomputable def hadamard : Matrix (Fin 2) (Fin 2) ℂ :=
  ((√2)⁻¹ : ℂ) • !![1, 1; 1, -1]

theorem inv_sqrt_two_mul : (((√2 : ℝ) : ℂ)⁻¹) * ((√2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem hadamard_star : hadamardᴴ = hadamard := by
  unfold hadamard
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem hadamard_mul : hadamard * hadamard = 1 := by
  unfold hadamard
  rw [smul_mul_smul_comm, inv_sqrt_two_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

theorem hadamard_conj (p : ℝ) : hadamard * diagonal (fun x => (siteWeight p x : ℂ)) * hadamardᴴ
    = !![1 / 2, (p : ℂ) / 2; (p : ℂ) / 2, 1 / 2] := by
  rw [hadamard_star]
  unfold hadamard
  rw [smul_mul_assoc, smul_mul_smul_comm, inv_sqrt_two_mul]
  ext i j
  rw [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, mul_diagonal, mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp [siteWeight] <;> ring

theorem tensor_hadamard_mem : tensor (fun _ : V => hadamard) ∈ unitaryGroup (Config V) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, tensor_conjTranspose, tensor_mul, ← tensor_one]
  congr 1
  funext i
  rw [hadamard_star, hadamard_mul]

theorem diagonal_weight (p : ℝ) : diagonal (fun s : Config V => (weight p s : ℂ))
    = tensor fun _ => diagonal fun x => (siteWeight p x : ℂ) := by
  ext s t
  unfold tensor weight
  by_cases h : s = t
  · subst h
    simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    rw [diagonal_apply_ne _ h, Finset.prod_eq_zero (Finset.mem_univ i)]
    exact diagonal_apply_ne _ hi

/-- The product trial state `⨂ᵢ ½ (1 + p σˣ)`. -/
theorem trial_eq (p : ℝ) : ofEigen (tensor fun _ : V => hadamard) (weight p)
    = tensor fun _ => !![1 / 2, (p : ℂ) / 2; (p : ℂ) / 2, 1 / 2] := by
  unfold ofEigen
  rw [diagonal_weight, tensor_conjTranspose, tensor_mul, tensor_mul]
  congr 1
  funext i
  exact hadamard_conj p

theorem sum_siteWeight (p : ℝ) : ∑ x, siteWeight p x = 1 := by
  rw [Fin.sum_univ_two]
  simp [siteWeight]
  ring

theorem siteWeight_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (x : Fin 2) : 0 ≤ siteWeight p x := by
  fin_cases x <;> simp [siteWeight] <;> linarith

theorem weight_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (s : Config V) : 0 ≤ weight p s :=
  Finset.prod_nonneg fun _ _ => siteWeight_nonneg h0 h1 _

theorem sum_weight (p : ℝ) : ∑ s : Config V, weight p s = 1 := by
  have h := Finset.prod_univ_sum (fun _ : V => (Finset.univ : Finset (Fin 2)))
    fun _ x => siteWeight p x
  rw [Fintype.piFinset_univ] at h
  unfold weight
  rw [← h]
  simp only [sum_siteWeight, Finset.prod_const_one]

/-- The entropy of the product state is the sum of the entropies of the sites. -/
theorem sum_weight_log (p : ℝ) : ∑ s : Config V, weight p s * Real.log (weight p s)
    = -(Fintype.card V * Real.binEntropy ((1 + p) / 2)) := by
  have h1 : ∀ s : Config V, weight p s * Real.log (weight p s)
      = ∑ k, ∏ i, if i = k then siteWeight p (s i) * Real.log (siteWeight p (s i))
          else siteWeight p (s i) := by
    intro s
    have h2 : ∀ k, (∏ i, if i = k then siteWeight p (s i) * Real.log (siteWeight p (s i))
        else siteWeight p (s i)) = weight p s * Real.log (siteWeight p (s k)) := by
      intro k
      unfold weight
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
        ← Finset.mul_prod_erase Finset.univ (fun i => siteWeight p (s i)) (Finset.mem_univ k),
        ite_eq_left rfl, Finset.prod_congr rfl fun i hi =>
          ite_eq_right (Finset.ne_of_mem_erase hi)]
      ring
    rw [Finset.sum_congr rfl fun k _ => h2 k, ← Finset.mul_sum]
    by_cases h0 : ∃ i, siteWeight p (s i) = 0
    · obtain ⟨i, hi⟩ := h0
      have : weight p s = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
      rw [this, zero_mul, zero_mul]
    · push Not at h0
      unfold weight
      rw [Real.log_prod fun i _ => h0 i]
  rw [Finset.sum_congr rfl fun s _ => h1 s, Finset.sum_comm]
  have h3 : ∀ k : V, (∑ s : Config V, ∏ i, if i = k then
      siteWeight p (s i) * Real.log (siteWeight p (s i)) else siteWeight p (s i))
      = -Real.binEntropy ((1 + p) / 2) := by
    intro k
    have h := Finset.prod_univ_sum (fun _ : V => (Finset.univ : Finset (Fin 2)))
      fun i x => if i = k then siteWeight p x * Real.log (siteWeight p x) else siteWeight p x
    rw [Fintype.piFinset_univ] at h
    rw [← h, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
      Finset.prod_congr rfl fun i hi => by
        simp only [ite_eq_right (Finset.ne_of_mem_erase hi)]
        exact sum_siteWeight p]
    simp only [if_true, Finset.prod_const_one, mul_one, Fin.sum_univ_two]
    have h4 : 1 - (1 + p) / 2 = (1 - p) / 2 := by ring
    simp only [siteWeight, cons_val_zero, cons_val_one, h4, Real.negMulLog,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    ring
  rw [Finset.sum_congr rfl fun k _ => h3 k]
  simp

/-- The entries `2^{-N} p^{d(s,t)}` of the trial state. -/
noncomputable def trialEntry (p : ℝ) (s t : Config V) : ℝ :=
  ∏ i, if s i = t i then 1 / 2 else p / 2

theorem trial_apply (p : ℝ) (s t : Config V) :
    ofEigen (tensor fun _ : V => hadamard) (weight p) s t = (trialEntry p s t : ℂ) := by
  rw [trial_eq]
  unfold tensor trialEntry
  rw [Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  generalize s i = x
  generalize t i = y
  fin_cases x <;> fin_cases y <;> simp

omit [DecidableEq V] in
theorem trialEntry_nonneg {p : ℝ} (hp : 0 ≤ p) (s t : Config V) : 0 ≤ trialEntry p s t :=
  Finset.prod_nonneg fun i _ => by split_ifs <;> positivity

omit [DecidableEq V] in
theorem trialEntry_self (p : ℝ) (s : Config V) : trialEntry p s s = (1 / 2) ^ Fintype.card V := by
  simp [trialEntry]

theorem trialEntry_flip (p : ℝ) {i j : V} (hij : i ≠ j) (s : Config V) :
    trialEntry p (flipPair i j s) s = p ^ 2 * (1 / 2) ^ Fintype.card V := by
  have h1 : ∀ k, (if flipPair i j s k = s k then (1 / 2 : ℝ) else p / 2)
      = (if k = i ∨ k = j then p else 1) * (1 / 2) := by
    intro k
    have h := flipPair_ne_iff i j s k
    by_cases hk : k = i ∨ k = j
    · rw [ite_eq_left hk, ite_eq_right (Ne.symm (h.2 hk))]
      ring
    · rw [ite_eq_right hk, ite_eq_left (by by_contra hc; exact hk (h.1 (Ne.symm hc)))]
      ring
  unfold trialEntry
  rw [Finset.prod_congr rfl fun k _ => h1 k, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ]
  congr 1
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  have h2 : Finset.univ.filter (fun k => k = i ∨ k = j) = {i, j} := by
    ext k
    simp
  rw [h2, Finset.card_pair hij]

/-- The energy of the trial state in the comparison matrix. -/
theorem trial_energy_le (M : SpinModel V) {p : ℝ} (hp : 0 ≤ p) (c : V × V → ℝ)
    (hc : ∀ e ∈ M.edges, c e ≤ ‖flipEqual (M.J e)‖ + ‖flipOpposite (M.J e)‖) :
    (trace (ofEigen (tensor fun _ : V => hadamard) (weight p) * comparison M.hamiltonian)).re
      ≤ -(p ^ 2 * ∑ e ∈ M.edges, c e / 2) := by
  have h2N : ((1 : ℝ) / 2) ^ Fintype.card V * 2 ^ Fintype.card V = 1 := by
    rw [← mul_pow]
    norm_num
  have h1 : (trace (ofEigen (tensor fun _ : V => hadamard) (weight p) * comparison
      M.hamiltonian)).re
      = ∑ s : Config V, ((1 / 2) ^ Fintype.card V * (M.hamiltonian s s).re
        - ∑ t ∈ Finset.univ.erase s, trialEntry p t s * ‖M.hamiltonian s t‖) := by
    rw [trace_mul_comm, trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [diag_apply, Matrix.mul_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s),
      Complex.add_re, Complex.re_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · rw [trial_apply, trialEntry_self, mul_comm, Complex.re_ofReal_mul]
      simp [comparison]
    · refine Finset.sum_congr rfl fun t ht => ?_
      rw [trial_apply, mul_comm, Complex.re_ofReal_mul]
      simp [comparison, (Finset.ne_of_mem_erase ht).symm]
  have h2 : ∑ s : Config V, (M.hamiltonian s s).re = 0 := by
    have h := congrArg Complex.re (trace_hamiltonian M)
    rwa [trace, Complex.re_sum] at h
  have h3 : p ^ 2 * ∑ e ∈ M.edges, c e / 2
      ≤ ∑ s : Config V, ∑ t ∈ Finset.univ.erase s, trialEntry p t s * ‖M.hamiltonian s t‖ := by
    calc p ^ 2 * ∑ e ∈ M.edges, c e / 2
        ≤ ∑ e ∈ M.edges, ∑ s : Config V,
            trialEntry p (flipPair e.1 e.2 s) s * ‖M.hamiltonian s (flipPair e.1 e.2 s)‖ := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun e he => ?_
          rw [Finset.sum_congr rfl fun s _ => by
            rw [trialEntry_flip p (M.loopless e he), hamiltonian_flipPair M he s,
              bond_flipPair (M.loopless e he)], ← Finset.mul_sum,
            sum_equal_or_opposite (M.loopless e he)]
          have h4 := hc e he
          have h5 : p ^ 2 * (1 / 2) ^ Fintype.card V * (2 ^ Fintype.card V
              * ((‖flipEqual (M.J e)‖ + ‖flipOpposite (M.J e)‖) / 2))
              = p ^ 2 * ((‖flipEqual (M.J e)‖ + ‖flipOpposite (M.J e)‖) / 2) := by
            linear_combination (p ^ 2 * ((‖flipEqual (M.J e)‖ + ‖flipOpposite (M.J e)‖) / 2)) * h2N
          rw [h5]
          exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg p)
      _ = ∑ s : Config V, ∑ e ∈ M.edges,
            trialEntry p (flipPair e.1 e.2 s) s * ‖M.hamiltonian s (flipPair e.1 e.2 s)‖ :=
          Finset.sum_comm
      _ ≤ _ := by
          refine Finset.sum_le_sum fun s _ => ?_
          rw [← Finset.sum_image (f := fun t => trialEntry p t s * ‖M.hamiltonian s t‖)
            (flipPair_injOn M s)]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun t _ _ =>
            mul_nonneg (trialEntry_nonneg hp t s) (norm_nonneg _)
          intro t ht
          obtain ⟨e, _, rfl⟩ := Finset.mem_image.1 ht
          exact Finset.mem_erase.2 ⟨flipPair_ne _ _ _, Finset.mem_univ _⟩
  rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, h2, mul_zero, zero_sub]
  exact neg_le_neg h3

/-- The finite-temperature ceiling from the product trial state. -/
theorem freeEnergy_ceiling [Nonempty V] (M : SpinModel V)
    (u : V → specialUnitaryGroup (Fin 2) ℂ) {β : ℝ} (hβ : 0 < β) {p : ℝ} (h0 : 0 ≤ p)
    (h1 : p ≤ 1) :
    freeEnergy (Fintype.card V) β (comparison (rotated (siteRotation u) M.hamiltonian))
      ≤ -(p ^ 2 / 4) * M.bondSum - 1 / β * Real.binEntropy ((1 + p) / 2) := by
  rw [rotated_hamiltonian]
  set A := comparison (M.rotate u).hamiltonian with hA
  have hAh : A.IsHermitian := comparison_isHermitian (hamiltonian_isHermitian _)
  have hK : (-(β : ℂ) • A).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_smul, hAh.eq]
    simp
  have h2 := gibbs_ofEigen hK (tensor_hadamard_mem (V := V)) (weight p) (weight_nonneg h0 h1)
    (sum_weight p)
  rw [sum_weight_log, mul_smul_comm, trace_smul, smul_eq_mul, ← Complex.ofReal_neg,
    Complex.re_ofReal_mul, Complex.ofReal_neg] at h2
  have h3 := trial_energy_le (M.rotate u) h0 (fun e => 1 / 2 * sigmaMin (M.J e)) fun e _ =>
    flip_floor (M.J e) _ _ (mem_specialOrthogonalGroup_iff.1 (adjointRotation_mem (u e.1))).1
      (mem_specialOrthogonalGroup_iff.1 (adjointRotation_mem (u e.2))).1
  have hN : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  have h4 : p ^ 2 * ∑ e ∈ (M.rotate u).edges, 1 / 2 * sigmaMin (M.J e) / 2
      = p ^ 2 / 4 * (M.bondSum * Fintype.card V) := by
    unfold SpinModel.bondSum
    rw [div_mul_cancel₀ _ hN.ne', Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring
  rw [h4, ← hA] at h3
  unfold freeEnergy
  rw [div_le_iff₀ (by positivity)]
  have h5 : (-(p ^ 2 / 4) * M.bondSum - 1 / β * Real.binEntropy ((1 + p) / 2))
      * (β * Fintype.card V) = -(β * (p ^ 2 / 4 * (M.bondSum * Fintype.card V)))
        - Fintype.card V * Real.binEntropy ((1 + p) / 2) := by
    field_simp
  rw [h5]
  have h6 := mul_le_mul_of_nonneg_left h3 hβ.le
  linarith

end SignFloor
