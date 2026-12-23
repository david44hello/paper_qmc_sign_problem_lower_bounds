/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SignFloor.Fock.Bipartite
public import SignFloor.Trotter
public import SignFloor.Gibbs

/-!
# Theorem 5: the charge field and the attractive Hubbard model

Replacing the weight of the charge field by its modulus turns the partition function of the
repulsive Hubbard model into the one of the attractive model at the same chemical potential.
-/

@[expose] public section

open Matrix MeasureTheory Filter Topology ProbabilityTheory

namespace SignFloor

variable {M : ℕ}

noncomputable section

/-- The field with the values `±1` that belongs to a choice of one bit for each slice and site. -/
def signField {L : ℕ} (s : Fin L → Fin M → Fin 2) : Fin L → Fin M → ℝ :=
  fun l i => (-1) ^ (s l i : ℕ)

end

section Discrete

/-- The uniform probability measure on two points. -/
noncomputable def coin : Measure (Fin 2) := (2⁻¹ : ENNReal) • Measure.count

instance : IsProbabilityMeasure coin := ⟨by
  unfold coin
  rw [Measure.smul_apply, Measure.count_univ, smul_eq_mul]
  simp [ENNReal.inv_mul_cancel]⟩

theorem coin_singleton (a : Fin 2) : coin {a} = 2⁻¹ := by
  unfold coin
  rw [Measure.smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]

theorem integral_coin (f : Fin 2 → ℂ) : ∫ a, f a ∂coin = (f 0 + f 1) / 2 := by
  rw [integral_fintype Integrable.of_finite, Fin.sum_univ_two]
  simp only [measureReal_def, coin_singleton, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  rw [Complex.real_smul, Complex.real_smul]
  push_cast
  ring

theorem integral_coins {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {L : ℕ}
    (f : (Fin L → Fin M → Fin 2) → E) :
    ∫ s, f s ∂(Measure.pi fun _ => Measure.pi fun _ => coin)
      = ((1 / 2 : ℝ) ^ (L * M)) • ∑ s, f s := by
  rw [integral_fintype Integrable.of_finite, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  rw [measureReal_def, Measure.pi_singleton]
  simp only [Measure.pi_singleton, coin_singleton, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  rw [← pow_mul, mul_comm M L, one_div]

end Discrete

/-- The two forms of the centered interaction at one site, as a square of the charge and as a square
of the spin. -/
theorem theorem_5_interaction (U : ℝ) (i : Fin M) :
    (U : ℂ) • ((number (up i) - (1 / 2 : ℂ) • 1) * (number (down i) - (1 / 2 : ℂ) • 1))
        = (U / 2 : ℂ) • (number (up i) + number (down i) - 1) ^ 2 - (U / 4 : ℂ) • (1 : Op (Mode M))
      ∧ (U / 2 : ℂ) • (number (up i) - number (down i)) ^ 2 - (U / 4 : ℂ) • (1 : Op (Mode M))
        = -((U : ℂ) • ((number (up i) - (1 / 2 : ℂ) • 1)
          * (number (down i) - (1 / 2 : ℂ) • 1))) := by
  rw [number_eq, number_eq]
  constructor <;>
  · ext s t
    simp only [← diagonal_one, ← diagonal_smul, diagonal_sub, diagonal_add, diagonal_mul_diagonal,
      sq, diagonal_neg, diagonal_apply]
    split_ifs with h
    · simp only [Pi.smul_apply, smul_eq_mul]
      generalize s (up i) = a
      generalize s (down i) = b
      fin_cases a <;> fin_cases b <;> simp <;> ring
    · rfl

/-- The characteristic function of the Gaussian field at `α = √(Δτ U)`. -/
theorem gaussian_phase {x : ℝ} (hx : 0 ≤ x) :
    ∫ ω, Complex.exp (Complex.I * (√x * id ω : ℝ)) ∂(gaussianReal 0 1)
      = Complex.exp (-(x / 2 : ℝ)) := by
  have h1 := charFun_gaussianReal (μ := 0) (v := 1) (√x)
  rw [charFun_apply_real] at h1
  have h2 : ((√x : ℝ) : ℂ) ^ 2 = (x : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hx]
  rw [h2] at h1
  refine Eq.trans ?_ (h1.trans ?_)
  · congr 1
    funext ω
    congr 1
    simp only [id]
    push_cast
    ring
  · congr 1
    push_cast
    ring

/-- The exact identities with `L ≥ 1` slices and Gaussian fields: up to the factor
`e^{β M (U/4 - μ)}`, the partition function with `L` slices at `+U` is the integral of the weight
`w_L`. Complex conjugation of `B` reverses the field, the modulus of the weight is
`det (1 + B) det (1 + B*)`, and the integral of the modulus gives, with the same factor, the
partition function with `L` slices at `-U`. -/
theorem theorem_5_slices (T : Matrix (Fin M) (Fin M) ℝ) {β U : ℝ} (hβ : 0 ≤ β) (hU : 0 ≤ U)
    (μ : ℝ) {L : ℕ} (hL : 1 ≤ L) :
    Integrable (fieldWeight T μ (β / L) (√(β / L * U))) (gaussianField L M)
      ∧ slicedPartitionFunction T β μ U L = Complex.exp (β * M * (U / 4 - μ))
        * ∫ φ, fieldWeight T μ (β / L) (√(β / L * U)) φ ∂gaussianField L M
      ∧ (∀ φ : Fin L → Fin M → ℝ, conjugate (propagator T μ (β / L) (√(β / L * U)) φ)
        = propagator T μ (β / L) (√(β / L * U)) (-φ))
      ∧ (∀ φ : Fin L → Fin M → ℝ, ((‖fieldWeight T μ (β / L) (√(β / L * U)) φ‖ : ℝ) : ℂ)
        = det (1 + propagator T μ (β / L) (√(β / L * U)) φ)
          * det (1 + conjugate (propagator T μ (β / L) (√(β / L * U)) φ)))
      ∧ (modulusPartitionFunction T β μ U L : ℂ) = slicedPartitionFunction T β μ (-U) L := by
  have h1 := gaussian_phase (x := β / L * U) (by positivity)
  obtain ⟨h2, h3, h4⟩ := slicedPartitionFunction_field (μ := μ) measurable_id T
    (Nat.one_le_iff_ne_zero.1 hL) h1
  refine ⟨h2, ?_, fun φ => ?_, fun φ => norm_fieldWeight T μ _ _ φ, h4.symm⟩
  swap
  · rw [conjugate_propagator, neg_one_smul]
  rw [h3]
  congr 1
  push_cast
  rfl

/-- There is a real coupling `λ` with `cos λ = e^{-Δτ U / 2}`. -/
theorem theorem_5_binary_coupling {β U : ℝ} (hβ : 0 ≤ β) (hU : 0 ≤ U) (L : ℕ) :
    ∃ lam ∈ Set.Icc 0 (Real.pi / 2), Real.cos lam = Real.exp (-(β / L * U / 2)) := by
  have h1 : Real.exp (-(β / L * U / 2)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have h2 := (Real.exp_pos (-(β / L * U / 2))).le
  exact ⟨Real.arccos _, ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.2 h2⟩,
    Real.cos_arccos (by linarith) h1⟩

/-- The same identities for the binary field `s_{i,l} = ±1` with `cos λ = e^{-Δτ U / 2}`. -/
theorem theorem_5_binary (T : Matrix (Fin M) (Fin M) ℝ) {β U lam : ℝ} (μ : ℝ) {L : ℕ}
    (hL : 1 ≤ L) (hlam : Real.cos lam = Real.exp (-(β / L * U / 2))) :
    slicedPartitionFunction T β μ U L = Complex.exp (β * M * (U / 4 - μ))
        * ((1 / 2) ^ (L * M) * ∑ s : Fin L → Fin M → Fin 2,
          fieldWeight T μ (β / L) lam (signField s))
      ∧ slicedPartitionFunction T β μ (-U) L = ((Real.exp (β * M * (U / 4 - μ))
        * ((1 / 2) ^ (L * M) * ∑ s : Fin L → Fin M → Fin 2,
          ‖fieldWeight T μ (β / L) lam (signField s)‖) : ℝ) : ℂ) := by
  have h1 : ∫ a : Fin 2, Complex.exp (Complex.I * (lam * (-1) ^ (a : ℕ) : ℝ)) ∂coin
      = Complex.exp (-(β / L * U / 2 : ℝ)) := by
    rw [integral_coin, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← hlam, Complex.ofReal_cos,
      Complex.cos]
    congr 2
    · congr 1
      simp [mul_comm]
    · congr 1
      simp [mul_comm]
  obtain ⟨-, h3, h4⟩ := slicedPartitionFunction_field (μ := μ)
    (X := fun a : Fin 2 => (-1 : ℝ) ^ (a : ℕ)) measurable_from_top T
    (Nat.one_le_iff_ne_zero.1 hL) h1
  rw [integral_coins] at h3 h4
  refine ⟨?_, h4⟩
  rw [h3, Complex.real_smul]
  push_cast
  rfl

/-- The partition functions with `L` slices converge to the partition function. -/
theorem tendsto_slicedPartitionFunction (T : Matrix (Fin M) (Fin M) ℝ) (β μ U : ℝ) :
    Tendsto (fun L : ℕ => slicedPartitionFunction T β μ U L) atTop
      (𝓝 (partitionFunction T β μ U)) := by
  simp only [slicedPartitionFunction_trace_eq]
  have h1 := tendsto_trotter (-(β : ℂ) • hoppingPart T μ) (-(β : ℂ) • interactionPart M U)
  rw [← smul_add] at h1
  exact ((Continuous.matrix_trace continuous_id).tendsto _).comp h1

theorem tendsto_modulusPartitionFunction (T : Matrix (Fin M) (Fin M) ℝ) {β U : ℝ} (hβ : 0 ≤ β)
    (hU : 0 ≤ U) (μ : ℝ) :
    Tendsto (fun L : ℕ => modulusPartitionFunction T β μ U L) atTop
      (𝓝 (partitionFunction T β μ (-U)).re) := by
  have h1 := (Complex.continuous_re.tendsto _).comp (tendsto_slicedPartitionFunction T β μ (-U))
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with L hL
  rw [Function.comp_apply, ← (theorem_5_slices T hβ hU μ hL).2.2.2.2, Complex.ofReal_re]

/-- In the limit of infinitely many slices the partition function of the modulus is the partition
function of the attractive model at the same chemical potential. -/
theorem theorem_5_limit (T : Matrix (Fin M) (Fin M) ℝ) {β U : ℝ} (hβ : 0 ≤ β) (hU : 0 ≤ U)
    (μ : ℝ) :
    Tendsto (fun L : ℕ => slicedPartitionFunction T β μ U L) atTop
        (𝓝 (partitionFunction T β μ U))
      ∧ Tendsto (fun L : ℕ => (modulusPartitionFunction T β μ U L : ℂ)) atTop
        (𝓝 (partitionFunction T β μ (-U))) := by
  refine ⟨tendsto_slicedPartitionFunction T β μ U, ?_⟩
  refine (tendsto_slicedPartitionFunction T β μ (-U)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with L hL
  exact (theorem_5_slices T hβ hU μ hL).2.2.2.2.symm

theorem partitionFunction_pos {T : Matrix (Fin M) (Fin M) ℝ} (hT : T.IsSymm) (β μ U : ℝ) :
    0 < (partitionFunction T β μ U).re := by
  unfold partitionFunction
  rw [← Complex.ofReal_neg, trace_exp_smul (centeredHubbard_isHermitian hT μ U), Complex.ofReal_re]
  exact Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty

/-- The partition function at `+U` is at most the one at `-U`. -/
theorem partitionFunction_le (T : Matrix (Fin M) (Fin M) ℝ) {β U : ℝ} (hβ : 0 ≤ β) (hU : 0 ≤ U)
    (μ : ℝ) : ‖partitionFunction T β μ U‖ ≤ (partitionFunction T β μ (-U)).re := by
  refine le_of_tendsto_of_tendsto (tendsto_slicedPartitionFunction T β μ U).norm
    (tendsto_modulusPartitionFunction T hβ hU μ) ?_
  filter_upwards [eventually_ge_atTop 1] with L hL
  rw [(theorem_5_slices T hβ hU μ hL).2.1, norm_mul]
  unfold modulusPartitionFunction
  have h1 : (β * M * (U / 4 - μ) : ℂ) = ((β * M * (U / 4 - μ) : ℝ) : ℂ) := by push_cast; rfl
  rw [h1, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (Real.exp_pos _).le

/-- For `M ≥ 1` sites, a symmetric `T`, `β > 0` and `U ≥ 0`, the sign cost of the charge field is the
difference of the free energies at `+U` and `-U`, and it is nonnegative. -/
theorem theorem_5_cost (hM : 1 ≤ M) {T : Matrix (Fin M) (Fin M) ℝ} (hT : T.IsSymm) {β U : ℝ} (hβ : 0 < β)
    (hU : 0 ≤ U) (μ : ℝ) :
    fieldCost T β μ U = grandFreeEnergy T β μ U - grandFreeEnergy T β μ (-U)
      ∧ 0 ≤ fieldCost T β μ U := by
  have h1 : fieldCost T β μ U = grandFreeEnergy T β μ U - grandFreeEnergy T β μ (-U) := by
    unfold fieldCost
    rw [(tendsto_modulusPartitionFunction T hβ.le hU μ).limUnder_eq]
    rfl
  refine ⟨h1, ?_⟩
  rw [h1, sub_nonneg]
  unfold grandFreeEnergy freeEnergy
  refine div_le_div_of_nonneg_right (neg_le_neg ?_) (mul_pos hβ (Nat.cast_pos.2 hM)).le
  exact Real.log_le_log (partitionFunction_pos hT β μ U)
    ((Complex.re_le_norm _).trans (partitionFunction_le T hβ.le hU μ))

/-- On a bipartite lattice at `μ = 0`, where a symmetric hopping joins only sites of different
sublattices, and for `M ≥ 1`, `β > 0` and `U ≥ 0`, the weight is nonnegative, the partition functions at `+U`
and `-U` agree, and the sign cost vanishes. -/
theorem theorem_5_bipartite (hM : 1 ≤ M) {T : Matrix (Fin M) (Fin M) ℝ} (hT : T.IsSymm)
    {c : Fin M → Bool} (hc : ∀ i j, T i j ≠ 0 → c i ≠ c j) {β U : ℝ} (hβ : 0 < β) (hU : 0 ≤ U) :
    (∀ (L : ℕ) (φ : Fin L → Fin M → ℝ), fieldWeight T 0 (β / L) (√(β / L * U)) φ
        = ((‖fieldWeight T 0 (β / L) (√(β / L * U)) φ‖ : ℝ) : ℂ))
      ∧ (∀ L : ℕ, 1 ≤ L →
        slicedPartitionFunction T β 0 U L = slicedPartitionFunction T β 0 (-U) L)
      ∧ partitionFunction T β 0 U = partitionFunction T β 0 (-U)
      ∧ fieldCost T β 0 U = 0 := by
  have h1 : ∀ L : ℕ, 1 ≤ L →
      slicedPartitionFunction T β 0 U L = slicedPartitionFunction T β 0 (-U) L := fun L hL => by
    obtain ⟨-, h2, -, -, h3⟩ := theorem_5_slices T hβ.le hU 0 hL
    rw [← h3, h2]
    unfold modulusPartitionFunction
    rw [Complex.ofReal_mul, ← integral_complex_ofReal]
    simp only [← fieldWeight_bipartite hT hc]
    push_cast
    rfl
  have h2 : partitionFunction T β 0 U = partitionFunction T β 0 (-U) := by
    refine tendsto_nhds_unique (tendsto_slicedPartitionFunction T β 0 U)
      ((tendsto_slicedPartitionFunction T β 0 (-U)).congr' ?_)
    filter_upwards [eventually_ge_atTop 1] with L hL
    exact (h1 L hL).symm
  refine ⟨fun L φ => fieldWeight_bipartite hT hc _ _ φ, h1, h2, ?_⟩
  rw [(theorem_5_cost hM hT hβ hU 0).1, sub_eq_zero]
  unfold partitionFunction at h2
  unfold grandFreeEnergy freeEnergy
  rw [h2]

end SignFloor
