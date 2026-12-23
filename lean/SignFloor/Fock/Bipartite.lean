/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SignFloor.Fock.Decoupling

/-!
# The weight of the charge field

The modulus of the weight of the charge field is the weight of the spin field for the opposite
interaction. On a bipartite lattice at `μ = 0` the weight is nonnegative.
-/

@[expose] public section

open Matrix MeasureTheory

namespace SignFloor

variable {M : ℕ}

section Conjugate

theorem conjugate_mul {l m n : Type*} [Fintype m] (A : Matrix l m ℂ) (B : Matrix m n ℂ) :
    conjugate (A * B) = conjugate A * conjugate B := by
  unfold conjugate
  exact Matrix.map_mul

theorem conjugate_prod_ofFn {n : Type*} [Fintype n] [DecidableEq n] {L : ℕ}
    (F : Fin L → Matrix n n ℂ) :
    conjugate (List.ofFn F).prod = (List.ofFn fun l => conjugate (F l)).prod := by
  induction L with
  | zero =>
    ext a b
    by_cases h : a = b <;> simp [conjugate, h]
  | succ L ih => rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
      conjugate_mul, ih]

theorem conjugate_exp_real (T : Matrix (Fin M) (Fin M) ℝ) (τ : ℝ) :
    conjugate (NormedSpace.exp (-(τ : ℂ) • T.map Complex.ofReal))
      = NormedSpace.exp (-(τ : ℂ) • T.map Complex.ofReal) := by
  rw [conjugate_eq, ← exp_conjTranspose, ← exp_transpose]
  congr 1
  ext i j
  simp

theorem conjugate_slicePropagator (T : Matrix (Fin M) (Fin M) ℝ) (μ τ α : ℝ) (x : Fin M → ℝ) :
    conjugate (slicePropagator T μ τ α x) = slicePropagator T μ τ α ((-1 : ℝ) • x) := by
  unfold slicePropagator
  rw [conjugate_mul, conjugate_exp_real]
  congr 1
  ext i j
  by_cases h : i = j
  · subst h
    simp only [conjugate, map_apply, diagonal_apply_eq, ← Complex.exp_conj]
    congr 1
    simp
  · simp [conjugate, h]

/-- Complex conjugation reverses the sign of the field. -/
theorem conjugate_propagator (T : Matrix (Fin M) (Fin M) ℝ) (μ τ α : ℝ) {L : ℕ}
    (φ : Fin L → Fin M → ℝ) :
    conjugate (propagator T μ τ α φ) = propagator T μ τ α ((-1 : ℝ) • φ) := by
  unfold propagator
  rw [conjugate_prod_ofFn]
  simp only [conjugate_slicePropagator, Pi.smul_apply]

theorem det_one_add_conjugate {n : Type*} [Fintype n] [DecidableEq n] (B : Matrix n n ℂ) :
    det (1 + conjugate B) = (starRingEnd ℂ) (det (1 + B)) := by
  rw [RingHom.map_det]
  congr 1
  ext a b
  by_cases h : a = b <;> simp [conjugate, h]

theorem norm_fieldWeight (T : Matrix (Fin M) (Fin M) ℝ) (μ τ α : ℝ) {L : ℕ}
    (φ : Fin L → Fin M → ℝ) :
    ((‖fieldWeight T μ τ α φ‖ : ℝ) : ℂ)
      = det (1 + propagator T μ τ α φ) * det (1 + conjugate (propagator T μ τ α φ)) := by
  have h1 : -(Complex.I * α * ∑ l, ∑ i, (φ l i : ℂ))
      = ((-(α * ∑ l, ∑ i, φ l i) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  unfold fieldWeight
  rw [norm_mul, norm_mul, h1, Complex.norm_exp_ofReal_mul_I, one_mul, det_one_add_conjugate,
    Complex.mul_conj']
  push_cast
  ring

end Conjugate

section Field

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν] {X : Ω → ℝ}

/-- The repulsive partition function is the average of the weight, and the attractive partition
function is the average of its modulus. -/
theorem slicedPartitionFunction_field (hX : Measurable X) (T : Matrix (Fin M) (Fin M) ℝ)
    {β μ U α : ℝ} {L : ℕ} (hL : L ≠ 0)
    (h1 : ∫ ω, Complex.exp (Complex.I * (α * X ω : ℝ)) ∂ν
      = Complex.exp (-(β / L * U / 2 : ℝ))) :
    Integrable (fun φ : Fin L → Fin M → Ω => fieldWeight T μ (β / L) α fun l i => X (φ l i))
        (Measure.pi fun _ => Measure.pi fun _ => ν)
      ∧ slicedPartitionFunction T β μ U L = ((Real.exp (β * M * (U / 4 - μ)) : ℝ) : ℂ)
        * ∫ φ : Fin L → Fin M → Ω, fieldWeight T μ (β / L) α (fun l i => X (φ l i))
          ∂(Measure.pi fun _ => Measure.pi fun _ => ν)
      ∧ slicedPartitionFunction T β μ (-U) L = ((Real.exp (β * M * (U / 4 - μ))
        * ∫ φ : Fin L → Fin M → Ω, ‖fieldWeight T μ (β / L) α fun l i => X (φ l i)‖
          ∂(Measure.pi fun _ => Measure.pi fun _ => ν) : ℝ) : ℂ) := by
  obtain ⟨h2, h3⟩ := slicedPartitionFunction_eq (μ := μ) hX T hL (Or.inl rfl) h1
  obtain ⟨-, h4⟩ := slicedPartitionFunction_eq (μ := μ) hX T hL (Or.inr rfl) h1
  have h5 : ∀ φ : Fin L → Fin M → Ω,
      Complex.exp (-(Complex.I * α * ((1 + ((1 : ℝ) : ℂ)) / 2) * ∑ l, ∑ i, (X (φ l i) : ℂ)))
          * (det (1 + propagator T μ (β / L) α fun l i => X (φ l i))
            * det (1 + propagator T μ (β / L) α ((1 : ℝ) • fun l i => X (φ l i))))
        = fieldWeight T μ (β / L) α fun l i => X (φ l i) := fun φ => by
    have h6 : (1 + ((1 : ℝ) : ℂ)) / 2 = 1 := by norm_num
    rw [one_smul, h6, mul_one]
    rfl
  have h7 : ∀ φ : Fin L → Fin M → Ω,
      Complex.exp (-(Complex.I * α * ((1 + ((-1 : ℝ) : ℂ)) / 2) * ∑ l, ∑ i, (X (φ l i) : ℂ)))
          * (det (1 + propagator T μ (β / L) α fun l i => X (φ l i))
            * det (1 + propagator T μ (β / L) α ((-1 : ℝ) • fun l i => X (φ l i))))
        = ((‖fieldWeight T μ (β / L) α fun l i => X (φ l i)‖ : ℝ) : ℂ) := fun φ => by
    have h6 : (1 + ((-1 : ℝ) : ℂ)) / 2 = 0 := by norm_num
    rw [norm_fieldWeight, conjugate_propagator, h6, mul_zero, zero_mul, neg_zero, Complex.exp_zero,
      one_mul]
  simp only [h5] at h2 h3
  simp only [h7] at h4
  rw [one_mul, ← Complex.ofReal_exp] at h3
  rw [neg_one_mul, ← Complex.ofReal_exp, integral_complex_ofReal, ← Complex.ofReal_mul] at h4
  exact ⟨h2, h3, h4⟩

end Field

section Bipartite

variable {T : Matrix (Fin M) (Fin M) ℝ} {c : Fin M → Bool}

/-- The sign `±1` of the two sublattices. -/
def sublatticeSign (c : Fin M → Bool) (i : Fin M) : ℂ := if c i then 1 else -1

theorem sublatticeSign_ne_zero (i : Fin M) : sublatticeSign c i ≠ 0 := by
  unfold sublatticeSign
  split_ifs <;> simp

theorem exp_mul_sign (hc : ∀ i j, T i j ≠ 0 → c i ≠ c j) (τ : ℝ) :
    NormedSpace.exp (-(τ : ℂ) • T.map Complex.ofReal) * diagonal (sublatticeSign c)
      * NormedSpace.exp (-(τ : ℂ) • T.map Complex.ofReal) = diagonal (sublatticeSign c) := by
  have h1 : (-(τ : ℂ) • T.map Complex.ofReal) * diagonal (sublatticeSign c)
      = diagonal (sublatticeSign c) * (-(-(τ : ℂ) • T.map Complex.ofReal)) := by
    ext i j
    rw [mul_diagonal, diagonal_mul, Matrix.neg_apply, Matrix.smul_apply, map_apply]
    by_cases h : T i j = 0
    · simp [h]
    · have h2 := hc i j h
      have h3 : sublatticeSign c j = -sublatticeSign c i := by
        unfold sublatticeSign
        cases h4 : c i <;> cases h5 : c j <;> simp_all
      rw [h3]
      ring
  rw [exp_mul_intertwine h1, Matrix.mul_assoc,
    ← Matrix.exp_add_of_commute _ _ (Commute.refl (-(τ : ℂ) • T.map Complex.ofReal)).neg_left,
    neg_add_cancel,
    NormedSpace.exp_zero, Matrix.mul_one]

theorem det_exp_bipartite (hc : ∀ i j, T i j ≠ 0 → c i ≠ c j) (τ : ℝ) :
    det (NormedSpace.exp (-(τ : ℂ) • T.map Complex.ofReal)) = 1 := by
  have h1 := congrArg det (exp_mul_sign hc (τ / 2))
  have h2 : det (diagonal (sublatticeSign c)) ≠ 0 := by
    rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun i _ => sublatticeSign_ne_zero i
  rw [det_mul, det_mul] at h1
  have h3 : -(τ : ℂ) • T.map Complex.ofReal = -((τ / 2 : ℝ) : ℂ) • T.map Complex.ofReal
      + -((τ / 2 : ℝ) : ℂ) • T.map Complex.ofReal := by
    rw [← add_smul]
    congr 1
    push_cast
    ring
  rw [h3, Matrix.exp_add_of_commute _ _ (Commute.refl _), det_mul]
  exact mul_right_cancel₀ h2 (by linear_combination h1)

theorem slicePropagator_sign (hT : T.IsSymm) (hc : ∀ i j, T i j ≠ 0 → c i ≠ c j) (τ α : ℝ)
    (x : Fin M → ℝ) : slicePropagator T 0 τ α x * diagonal (sublatticeSign c)
      * (slicePropagator T 0 τ α x)ᴴ = diagonal (sublatticeSign c) := by
  have h1 : (NormedSpace.exp (-(τ : ℂ) • T.map Complex.ofReal))ᴴ
      = NormedSpace.exp (-(τ : ℂ) • T.map Complex.ofReal) := by
    rw [← exp_conjTranspose]
    congr 1
    ext i j
    simp [hT.apply]
  have h2 : (diagonal fun i => Complex.exp (τ * (0 : ℝ) + Complex.I * α * x i))
      * diagonal (sublatticeSign c)
      * (diagonal fun i => Complex.exp (τ * (0 : ℝ) + Complex.I * α * x i))ᴴ
      = diagonal (sublatticeSign c) := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext i
    have h3 : Complex.exp (τ * (0 : ℝ) + Complex.I * α * x i)
        * star (Complex.exp (τ * (0 : ℝ) + Complex.I * α * x i)) = 1 := by
      rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
      simp
    rw [Pi.star_apply, mul_right_comm, h3, one_mul]
  unfold slicePropagator
  rw [conjTranspose_mul, h1]
  calc _ = NormedSpace.exp (-(τ : ℂ) • T.map Complex.ofReal)
        * ((diagonal fun i => Complex.exp (τ * (0 : ℝ) + Complex.I * α * x i))
          * diagonal (sublatticeSign c)
          * (diagonal fun i => Complex.exp (τ * (0 : ℝ) + Complex.I * α * x i))ᴴ)
        * NormedSpace.exp (-(τ : ℂ) • T.map Complex.ofReal) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h2, exp_mul_sign hc]

theorem propagator_sign (hT : T.IsSymm) (hc : ∀ i j, T i j ≠ 0 → c i ≠ c j) (τ α : ℝ) {L : ℕ}
    (φ : Fin L → Fin M → ℝ) : propagator T 0 τ α φ * diagonal (sublatticeSign c)
      * (propagator T 0 τ α φ)ᴴ = diagonal (sublatticeSign c) := by
  unfold propagator
  induction L with
  | zero => simp
  | succ L ih =>
    rw [List.ofFn_succ, List.prod_cons, conjTranspose_mul]
    have h1 := ih fun l => φ l.succ
    calc _ = slicePropagator T 0 τ α (φ 0)
          * ((List.ofFn fun l : Fin L => slicePropagator T 0 τ α (φ l.succ)).prod
            * diagonal (sublatticeSign c)
            * ((List.ofFn fun l : Fin L => slicePropagator T 0 τ α (φ l.succ)).prod)ᴴ)
          * (slicePropagator T 0 τ α (φ 0))ᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1, slicePropagator_sign hT hc]

theorem det_propagator (hc : ∀ i j, T i j ≠ 0 → c i ≠ c j) (τ α : ℝ) {L : ℕ}
    (φ : Fin L → Fin M → ℝ) :
    det (propagator T 0 τ α φ) = Complex.exp (Complex.I * α * ∑ l, ∑ i, (φ l i : ℂ)) := by
  unfold propagator
  induction L with
  | zero => simp
  | succ L ih =>
    rw [List.ofFn_succ, List.prod_cons, det_mul, ih, Fin.sum_univ_succ, mul_add, Complex.exp_add]
    congr 1
    unfold slicePropagator
    rw [det_mul, det_exp_bipartite hc, one_mul, det_diagonal, ← Complex.exp_sum, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by simp

/-- On a bipartite lattice at `μ = 0` the weight of the charge field equals its modulus. -/
theorem fieldWeight_bipartite (hT : T.IsSymm) (hc : ∀ i j, T i j ≠ 0 → c i ≠ c j) (τ α : ℝ)
    {L : ℕ} (φ : Fin L → Fin M → ℝ) :
    fieldWeight T 0 τ α φ = ((‖fieldWeight T 0 τ α φ‖ : ℝ) : ℂ) := by
  have h1 : (1 + propagator T 0 τ α φ) * (diagonal (sublatticeSign c) * (propagator T 0 τ α φ)ᴴ)
      = diagonal (sublatticeSign c) * (1 + propagator T 0 τ α φ)ᴴ := by
    rw [Matrix.add_mul, Matrix.one_mul, ← Matrix.mul_assoc, propagator_sign hT hc,
      conjTranspose_add, conjTranspose_one, Matrix.mul_add, Matrix.mul_one, add_comm]
  have h2 := congrArg det h1
  have h3 : det (diagonal (sublatticeSign c)) ≠ 0 := by
    rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun i _ => sublatticeSign_ne_zero i
  have h4 : Complex.exp (-(Complex.I * α * ∑ l, ∑ i, (φ l i : ℂ)))
      = star (Complex.exp (Complex.I * α * ∑ l, ∑ i, (φ l i : ℂ))) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp
  rw [det_mul, det_mul, det_mul, det_conjTranspose, det_conjTranspose, det_propagator hc,
    ← h4] at h2
  have h5 : det (1 + propagator T 0 τ α φ)
      * Complex.exp (-(Complex.I * α * ∑ l, ∑ i, (φ l i : ℂ)))
      = star (det (1 + propagator T 0 τ α φ)) :=
    mul_left_cancel₀ h3 (by linear_combination h2)
  rw [norm_fieldWeight, det_one_add_conjugate, ← Complex.star_def, ← h5]
  unfold fieldWeight
  ring

end Bipartite

end SignFloor
