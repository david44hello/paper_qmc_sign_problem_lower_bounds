/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SignFloor.Fock.Hubbard

/-!
# Auxiliary fields for the Hubbard interaction

The exponential of the interaction is an average over an auxiliary field of exponentials of
one-body operators. The field at a site may be Gaussian or take the two values `±1`.
-/

@[expose] public section

open Matrix MeasureTheory

namespace SignFloor

section Products

variable {n Ω : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace Ω]

/-- The average of a product of independent random matrices is the product of the averages. -/
theorem integral_prod_ofFn {ν : Measure Ω} [SigmaFinite ν] {f : Ω → Matrix n n ℂ}
    (hf : ∀ a b, Integrable (fun x => f x a b) ν) (L : ℕ) :
    ∀ a b, Integrable (fun φ : Fin L → Ω => (List.ofFn fun l => f (φ l)).prod a b)
        (Measure.pi fun _ => ν)
      ∧ ∫ φ : Fin L → Ω, (List.ofFn fun l => f (φ l)).prod a b ∂(Measure.pi fun _ => ν)
        = ((Matrix.of fun i j => ∫ x, f x i j ∂ν) ^ L) a b := by
  induction L with
  | zero =>
    intro a b
    have h1 : (Measure.pi fun _ : Fin 0 => ν) = Measure.dirac default := Measure.pi_of_empty _ _
    simp only [List.ofFn_zero, List.prod_nil, pow_zero]
    rw [h1]
    exact ⟨integrable_const _, by simp⟩
  | succ L ih =>
    intro a b
    have hm := (measurePreserving_piFinSuccAbove (fun _ : Fin (L + 1) => ν) 0).symm
    have h1 : ∀ y : Ω × (Fin L → Ω),
        (List.ofFn fun l => f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (L + 1) => Ω) 0).symm y
          l)).prod a b = ∑ c, f y.1 a c * (List.ofFn fun l => f (y.2 l)).prod c b := fun y => by
      rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
      rfl
    have h2 : ∀ c, Integrable (fun y : Ω × (Fin L → Ω) =>
        f y.1 a c * (List.ofFn fun l => f (y.2 l)).prod c b) (ν.prod (Measure.pi fun _ => ν)) :=
      fun c => (hf a c).mul_prod (ih c b).1
    have h3 := integrable_finsetSum Finset.univ fun c _ => h2 c
    refine ⟨?_, ?_⟩
    · rw [← hm.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)]
      exact h3.congr (Filter.Eventually.of_forall fun y => (h1 y).symm)
    · rw [← hm.integral_comp']
      simp only [h1]
      rw [pow_succ', Matrix.mul_apply]
      refine (integral_finsetSum Finset.univ fun c _ => h2 c).trans ?_
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← (ih c b).2]
      exact integral_prod_mul (fun x => f x a c)
        fun φ : Fin L → Ω => (List.ofFn fun l => f (φ l)).prod c b

/-- The trace of the average of a product of independent random matrices. -/
theorem integral_trace_prod_ofFn {ν : Measure Ω} [SigmaFinite ν] {f : Ω → Matrix n n ℂ}
    (hf : ∀ a b, Integrable (fun x => f x a b) ν) (L : ℕ) :
    Integrable (fun φ : Fin L → Ω => trace (List.ofFn fun l => f (φ l)).prod)
        (Measure.pi fun _ => ν)
      ∧ ∫ φ : Fin L → Ω, trace (List.ofFn fun l => f (φ l)).prod ∂(Measure.pi fun _ => ν)
        = trace ((Matrix.of fun i j => ∫ x, f x i j ∂ν) ^ L) := by
  unfold trace
  simp only [diag_apply]
  refine ⟨integrable_finsetSum _ fun a _ => (integral_prod_ofFn hf L a a).1, ?_⟩
  rw [integral_finsetSum _ fun a _ => (integral_prod_ofFn hf L a a).1]
  exact Finset.sum_congr rfl fun a _ => (integral_prod_ofFn hf L a a).2

end Products

noncomputable section

variable {M : ℕ}

/-- The operator `e^{i α ∑ x_i (n_{i↑} + ε n_{i↓} - (1 + ε) / 2)}` for a field `x` that couples to
the charge if `ε = 1` and to the spin if `ε = -1`. -/
def fieldOperator (α ε : ℝ) (x : Fin M → ℝ) : Op (Mode M) := diagonal fun s =>
  ∏ i, Complex.exp (Complex.I * α * x i
    * (((s (up i) : ℕ) : ℂ) + ε * ((s (down i) : ℕ) : ℂ) - (1 + ε) / 2))

end

section OneSlice

variable {M : ℕ}

theorem fieldOperator_eq (α ε : ℝ) (x : Fin M → ℝ) :
    fieldOperator α ε x = Complex.exp (-(Complex.I * α * ((1 + ε) / 2) * ∑ i, (x i : ℂ)))
      • NormedSpace.exp (quadratic (spinBlock (diagonal fun i => Complex.I * α * x i)
        (diagonal fun i => Complex.I * α * (ε * x i)))) := by
  rw [spinBlock_diagonal, exp_quadratic_diagonal, ← diagonal_smul]
  unfold fieldOperator
  congr 1
  funext s
  rw [Pi.smul_apply, smul_eq_mul, ← Complex.exp_add, ← Complex.exp_sum, sum_mode]
  congr 1
  simp only [modeEquiv_up, modeEquiv_down, Sum.elim_inl, Sum.elim_inr]
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem slicePropagator_eq (T : Matrix (Fin M) (Fin M) ℝ) (μ τ α : ℝ) (x : Fin M → ℝ) :
    slicePropagator T μ τ α x
      = NormedSpace.exp (-(τ : ℂ) • T.map Complex.ofReal + ((τ * μ : ℝ) : ℂ) • 1)
        * NormedSpace.exp (diagonal fun i => Complex.I * α * x i) := by
  unfold slicePropagator
  rw [add_comm, exp_smul_one_add, Matrix.exp_diagonal, Matrix.smul_mul, ← Matrix.mul_smul,
    ← diagonal_smul]
  congr 2
  funext i
  rw [Pi.smul_apply, Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, smul_eq_mul, ← Complex.exp_add]
  push_cast
  ring

/-- One slice in a fixed field: a scalar times an operator that is implemented by the one-particle
propagators of the two spin directions. -/
theorem slice_fieldOperator (T : Matrix (Fin M) (Fin M) ℝ) (μ τ α ε : ℝ) (x : Fin M → ℝ) :
    ∃ G : Op (Mode M), Implements (spinBlock (slicePropagator T μ τ α x)
        (slicePropagator T μ τ α (ε • x))) G ∧
      NormedSpace.exp (-(τ : ℂ) • hoppingPart T μ) * fieldOperator α ε x
        = (Complex.exp (-(τ * μ * M : ℝ))
            * Complex.exp (-(Complex.I * α * ((1 + ε) / 2) * ∑ i, (x i : ℂ)))) • G := by
  refine ⟨NormedSpace.exp (quadratic (spinBlock
      (-(τ : ℂ) • T.map Complex.ofReal + ((τ * μ : ℝ) : ℂ) • 1)
      (-(τ : ℂ) • T.map Complex.ofReal + ((τ * μ : ℝ) : ℂ) • 1)))
    * NormedSpace.exp (quadratic (spinBlock (diagonal fun i => Complex.I * α * x i)
        (diagonal fun i => Complex.I * α * (ε * x i)))), ?_, ?_⟩
  rotate_left
  · rw [exp_hoppingPart, fieldOperator_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  · have h := (implements_exp (spinBlock (-(τ : ℂ) • T.map Complex.ofReal + ((τ * μ : ℝ) : ℂ) • 1)
      (-(τ : ℂ) • T.map Complex.ofReal + ((τ * μ : ℝ) : ℂ) • 1))).mul
      (implements_exp (spinBlock (diagonal fun i => Complex.I * α * x i)
        (diagonal fun i => Complex.I * α * (ε * x i))))
    rw [exp_spinBlock, exp_spinBlock, spinBlock_mul] at h
    rw [slicePropagator_eq, slicePropagator_eq]
    simpa only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul] using h

/-- The trace of all slices in a fixed field. -/
theorem trace_slices (T : Matrix (Fin M) (Fin M) ℝ) (μ τ α ε : ℝ) {L : ℕ}
    (φ : Fin L → Fin M → ℝ) :
    trace (List.ofFn fun l => NormedSpace.exp (-(τ : ℂ) • hoppingPart T μ)
        * fieldOperator α ε (φ l)).prod
      = Complex.exp (-(L * (τ * μ * M) : ℝ))
        * (Complex.exp (-(Complex.I * α * ((1 + ε) / 2) * ∑ l, ∑ i, (φ l i : ℂ)))
          * (det (1 + propagator T μ τ α φ) * det (1 + propagator T μ τ α (ε • φ)))) := by
  choose G hG hG' using slice_fieldOperator T μ τ α ε
  have h1 : ∀ (c : Fin L → ℂ) (F : Fin L → Op (Mode M)),
      (List.ofFn fun l => c l • F l).prod = (∏ l, c l) • (List.ofFn F).prod := by
    intro c F
    clear φ
    induction L with
    | zero => simp
    | succ L ih =>
      rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, ih, Fin.prod_univ_succ,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have h2 := (implements_ofFn fun l => hG (φ l)).trace_eq
  rw [spinBlock_prod_ofFn, det_one_add_spinBlock] at h2
  simp only [hG']
  rw [h1, trace_smul, h2, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← Complex.exp_sum, ← Complex.exp_nat_mul, mul_assoc]
  congr 1
  · congr 1
    push_cast
    ring
  · congr 2
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum]

end OneSlice

section Average

variable {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {X : Ω → ℝ}

theorem integrable_phase (hX : Measurable X) (c : ℝ) :
    Integrable (fun ω => Complex.exp (Complex.I * (c * X ω : ℝ))) ν := by
  refine Integrable.of_bound (C := 1) ?_ (Filter.Eventually.of_forall fun ω => ?_)
  · exact (Complex.measurable_exp.comp (measurable_const.mul
      (Complex.measurable_ofReal.comp (measurable_const.mul hX)))).aestronglyMeasurable
  · rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- The average over the field at one site. -/
theorem site_average {τ U α ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (h1 : ∫ ω, Complex.exp (Complex.I * (α * X ω : ℝ)) ∂ν = Complex.exp (-(τ * U / 2 : ℝ)))
    (a b : Fin 2) :
    ∫ ω, Complex.exp (Complex.I * α * X ω * (((a : ℕ) : ℂ) + ε * ((b : ℕ) : ℂ) - (1 + ε) / 2)) ∂ν
      = Complex.exp (-(τ * U / 4 : ℝ)) * Complex.exp (-(τ * (ε * U) : ℝ)
        * ((((a : ℕ) : ℂ) - 1 / 2) * (((b : ℕ) : ℂ) - 1 / 2))) := by
  have h2 : ∫ ω, Complex.exp (-(Complex.I * (α * X ω : ℝ))) ∂ν
      = Complex.exp (-(τ * U / 2 : ℝ)) := by
    have h3 : ∀ ω, Complex.exp (-(Complex.I * (α * X ω : ℝ)))
        = (starRingEnd ℂ) (Complex.exp (Complex.I * (α * X ω : ℝ))) := fun ω => by
      rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
    simp only [h3]
    rw [integral_conj, h1, ← Complex.exp_conj, map_neg, Complex.conj_ofReal]
  rw [← Complex.exp_add]
  have key : ∀ (k : ℂ), (k = 1 ∨ k = -1 ∨ k = 0) →
      ∫ ω, Complex.exp (Complex.I * α * X ω * k) ∂ν = Complex.exp (-(τ * U / 2 : ℝ) * k ^ 2) := by
    rintro k (rfl | rfl | rfl)
    · rw [one_pow, mul_one, ← h1]
      congr 1
      funext ω
      push_cast
      ring_nf
    · rw [neg_one_sq, mul_one, ← h2]
      congr 1
      funext ω
      push_cast
      ring_nf
    · simp
  rcases hε with rfl | rfl <;> fin_cases a <;> fin_cases b
  all_goals
    refine (key _ (by norm_num)).trans ?_
    congr 1
    push_cast
    ring

/-- The exponential of the interaction is an average of exponentials of one-body operators. -/
theorem integral_fieldOperator (hX : Measurable X) {τ U α ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (h1 : ∫ ω, Complex.exp (Complex.I * (α * X ω : ℝ)) ∂ν = Complex.exp (-(τ * U / 2 : ℝ)))
    (s t : Config (Mode M)) :
    Integrable (fun x : Fin M → Ω => fieldOperator α ε (fun i => X (x i)) s t)
        (Measure.pi fun _ => ν)
      ∧ ∫ x : Fin M → Ω, fieldOperator α ε (fun i => X (x i)) s t ∂(Measure.pi fun _ => ν)
        = Complex.exp (-(M * (τ * U / 4) : ℝ))
          * NormedSpace.exp (-(τ : ℂ) • interactionPart M (ε * U)) s t := by
  unfold fieldOperator
  rw [exp_interactionPart]
  by_cases h : s = t
  · subst h
    simp only [diagonal_apply_eq]
    refine ⟨?_, ?_⟩
    · refine Integrable.fintype_prod (f := fun i ω => Complex.exp (Complex.I * α * X ω
        * (((s (up i) : ℕ) : ℂ) + ε * ((s (down i) : ℕ) : ℂ) - (1 + ε) / 2))) fun i => ?_
      have h2 := integrable_phase (ν := ν) hX
        (α * (((s (up i) : ℕ) : ℝ) + ε * ((s (down i) : ℕ) : ℝ) - (1 + ε) / 2))
      refine h2.congr (Filter.Eventually.of_forall fun ω => ?_)
      change Complex.exp _ = Complex.exp _
      congr 1
      push_cast
      ring
    · rw [integral_fintype_prod_eq_prod (fun i ω => Complex.exp (Complex.I * α * X ω
        * (((s (up i) : ℕ) : ℂ) + ε * ((s (down i) : ℕ) : ℂ) - (1 + ε) / 2)))]
      simp only [site_average hε h1]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Complex.exp_nat_mul]
      congr 2
      push_cast
      ring
  · simp [h]

/-- The partition function with `L` slices as an average over the auxiliary field, for a field that
couples to the charge (`ε = 1`) or to the spin (`ε = -1`). -/
theorem slicedPartitionFunction_eq (hX : Measurable X) (T : Matrix (Fin M) (Fin M) ℝ)
    {β μ U α ε : ℝ} {L : ℕ} (hL : L ≠ 0) (hε : ε = 1 ∨ ε = -1)
    (h1 : ∫ ω, Complex.exp (Complex.I * (α * X ω : ℝ)) ∂ν
      = Complex.exp (-(β / L * U / 2 : ℝ))) :
    Integrable (fun φ : Fin L → Fin M → Ω =>
        Complex.exp (-(Complex.I * α * ((1 + ε) / 2) * ∑ l, ∑ i, (X (φ l i) : ℂ)))
          * (det (1 + propagator T μ (β / L) α fun l i => X (φ l i))
            * det (1 + propagator T μ (β / L) α (ε • fun l i => X (φ l i)))))
        (Measure.pi fun _ => Measure.pi fun _ => ν)
      ∧ slicedPartitionFunction T β μ (ε * U) L = Complex.exp (β * M * (U / 4 - μ) : ℝ)
        * ∫ φ : Fin L → Fin M → Ω,
          Complex.exp (-(Complex.I * α * ((1 + ε) / 2) * ∑ l, ∑ i, (X (φ l i) : ℂ)))
            * (det (1 + propagator T μ (β / L) α fun l i => X (φ l i))
              * det (1 + propagator T μ (β / L) α (ε • fun l i => X (φ l i))))
          ∂(Measure.pi fun _ => Measure.pi fun _ => ν) := by
  set τ : ℝ := β / L with hτ
  let f : (Fin M → Ω) → Op (Mode M) := fun x =>
    NormedSpace.exp (-(τ : ℂ) • hoppingPart T μ) * fieldOperator α ε fun i => X (x i)
  have hf : ∀ s t, Integrable (fun x => f x s t) (Measure.pi fun _ => ν) := fun s t => by
    simp only [f, Matrix.mul_apply]
    exact integrable_finsetSum _ fun r _ => ((integral_fieldOperator hX hε h1 r t).1).const_mul _
  have hf' : (Matrix.of fun s t => ∫ x, f x s t ∂(Measure.pi fun _ => ν))
      = Complex.exp (-(M * (τ * U / 4) : ℝ)) • (NormedSpace.exp (-(τ : ℂ) • hoppingPart T μ)
        * NormedSpace.exp (-(τ : ℂ) • interactionPart M (ε * U))) := by
    ext s t
    rw [of_apply]
    simp only [f, Matrix.mul_apply]
    rw [integral_finsetSum _ fun r _ => ((integral_fieldOperator hX hε h1 r t).1).const_mul _,
      Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [integral_const_mul, (integral_fieldOperator hX hε h1 r t).2]
    ring
  obtain ⟨h2, h3⟩ := integral_trace_prod_ofFn hf L
  have h4 : ∀ φ : Fin L → Fin M → Ω, trace (List.ofFn fun l => f (φ l)).prod
      = Complex.exp (-(L * (τ * μ * M) : ℝ))
        * (Complex.exp (-(Complex.I * α * ((1 + ε) / 2) * ∑ l, ∑ i, (X (φ l i) : ℂ)))
          * (det (1 + propagator T μ τ α fun l i => X (φ l i))
            * det (1 + propagator T μ τ α (ε • fun l i => X (φ l i))))) := fun φ =>
    trace_slices T μ τ α ε fun l i => X (φ l i)
  simp only [h4] at h2 h3
  have h5 := h2.const_mul (Complex.exp (-(L * (τ * μ * M) : ℝ)))⁻¹
  simp only [inv_mul_cancel_left₀ (Complex.exp_ne_zero _)] at h5
  refine ⟨h5, ?_⟩
  rw [integral_const_mul, hf', smul_pow, trace_smul, smul_eq_mul] at h3
  have hL' : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hL
  have h6 : Complex.exp (β * M * (U / 4 - μ) : ℝ)
      = (Complex.exp (-(M * (τ * U / 4) : ℝ)) ^ L)⁻¹ * Complex.exp (-(L * (τ * μ * M) : ℝ)) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_add, hτ]
    congr 1
    rw [← Complex.ofReal_natCast]
    norm_cast
    field_simp
    ring
  rw [h6, mul_assoc, h3, inv_mul_cancel_left₀ (pow_ne_zero _ (Complex.exp_ne_zero _))]
  rfl

end Average

end SignFloor
