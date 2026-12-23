/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SignFloor.Cluster.TraceNorm
public import SignFloor.Cluster.Matching
public import SignFloor.Special

/-!
# Trace-norm floor for one bond between two clusters
-/

@[expose] public section

open Matrix
open scoped Kronecker ComplexOrder

namespace SignFloor

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem flipPart_single (a : A) (b : B) (J : ℝ) (UA : Op A) (UB : Op B) :
    flipPart (singleBond a b J) UA UB = ∑ κ, ((1 / 4 * J : ℝ) : ℂ) •
      (offDiag (rotatedPauli UA a κ) ⊗ₖ offDiag (rotatedPauli UB b κ)) := by
  rw [flipPart_eq, Fintype.sum_prod_type, Finset.sum_eq_single (a, b)]
  · simp [singleBond]
  · intro x _ hx
    refine Finset.sum_eq_zero fun κ _ => ?_
    have h : ¬ (x.1 = a ∧ x.2 = b) := fun h => hx (Prod.ext h.1 h.2)
    simp [singleBond, h]
  · simp

theorem hs_offDiag_right {n : Type*} [Fintype n] [DecidableEq n] (X Y : Matrix n n ℂ) :
    hs X (offDiag Y) = hs (offDiag X) (offDiag Y) := by
  unfold hs offDiag
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  split_ifs <;> simp

/-- The abbreviation `(1 - G_{a,a}) (1 - G_{b,b})`. -/
noncomputable def gramProduct (UA : Op A) (UB : Op B) (a : A) (b : B) :
    Matrix (Fin 3) (Fin 3) ℝ := (1 - gram UA a a) * (1 - gram UB b b)

theorem gram_symm (U : Op A) (a : A) (μ ν : Fin 3) : gram U a a μ ν = gram U a a ν μ := by
  unfold gram
  congr 1
  exact Finset.sum_congr rfl fun α _ => mul_comm _ _

/-- The pairing of the Pauli witness with a bond. -/
theorem hs_pauliWitness {UA : Op A} {UB : Op B} (hA : UA ∈ unitaryGroup (Config A) ℂ)
    (hB : UB ∈ unitaryGroup (Config B) ℂ) (a : A) (b : B) (J : ℝ)
    (M : Matrix (Fin 3) (Fin 3) ℝ) :
    hs (pauliWitness UA UB a b M) (flipPart (singleBond a b J) UA UB)
      = ((2 ^ Fintype.card A * 2 ^ Fintype.card B * (J / 4 *
          ∑ μ, ∑ ν, M μ ν * gramProduct UA UB a b μ ν) : ℝ) : ℂ) := by
  have h1 : ∀ μ ν κ, hs (rotatedPauli UA a μ ⊗ₖ rotatedPauli UB b ν)
      (offDiag (rotatedPauli UA a κ) ⊗ₖ offDiag (rotatedPauli UB b κ))
      = ((2 ^ Fintype.card A * 2 ^ Fintype.card B *
        ((1 - gram UA a a) μ κ * (1 - gram UB b b) κ ν) : ℝ) : ℂ) := by
    intro μ ν κ
    rw [hs_kronecker, hs_offDiag_right, hs_offDiag_right (rotatedPauli UB b ν),
      hs_offDiag_rotatedPauli hA, hs_offDiag_rotatedPauli hB, ← Complex.ofReal_mul]
    simp only [ite_true]
    congr 1
    have h2 : (1 - gram UB b b) ν κ = (1 - gram UB b b) κ ν := by
      rw [Matrix.sub_apply, Matrix.sub_apply, gram_symm, Matrix.one_apply, Matrix.one_apply]
      simp only [eq_comm]
    rw [h2]
    ring
  unfold pauliWitness
  rw [flipPart_single]
  simp only [hs_sum_left, hs_sum_right, hs_smul_left, hs_smul_right, h1]
  have h3 : ∀ μ ν, gramProduct UA UB a b μ ν
      = ∑ κ, (1 - gram UA a a) μ κ * (1 - gram UB b b) κ ν := fun μ ν => Matrix.mul_apply
  simp only [h3, Finset.mul_sum, Complex.ofReal_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun κ _ => ?_
  push_cast
  ring

theorem swapWitness_eq {UA : Op A} {UB : Op B} (hA : UA ∈ unitaryGroup (Config A) ℂ)
    (hB : UB ∈ unitaryGroup (Config B) ℂ) (a : A) (b : B) : swapWitness UA UB a b
      = ((1 / 2 : ℝ) : ℂ) • pauliWitness UA UB a b 1 + ((1 / 2 : ℝ) : ℂ) • 1 := by
  have hU : (UA ⊗ₖ UB)ᴴ * (UA ⊗ₖ UB) = 1 := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, show UAᴴ * UA = 1 from
      mem_unitaryGroup_iff'.1 hA, show UBᴴ * UB = 1 from mem_unitaryGroup_iff'.1 hB,
      one_kronecker_one]
  have h1 : rotated (UA ⊗ₖ UB) (1 : Matrix (Config A × Config B) (Config A × Config B) ℂ)
      = 1 := by
    unfold rotated
    rw [mul_one, hU]
  have h2 : ∀ μ, rotated (UA ⊗ₖ UB) (spin a μ ⊗ₖ spin b μ)
      = (1 / 4 : ℂ) • (rotatedPauli UA a μ ⊗ₖ rotatedPauli UB b μ) := by
    intro μ
    unfold spin rotatedPauli rotated
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_kronecker, kronecker_smul, smul_smul]
    norm_num
  unfold swapWitness pauliWitness
  rw [rotated_add, rotated_smul, rotated_smul, rotated_sum, h1]
  simp only [h2]
  congr 1
  · rw [← Finset.smul_sum, smul_smul]
    congr 1
    · norm_num
    · refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.sum_eq_single μ (fun ν _ h => by rw [Matrix.one_apply_ne h.symm]; simp) (by simp)]
      simp
  · norm_num

theorem hs_one_flipPart (J : A → B → ℝ) (UA : Op A) (UB : Op B) :
    hs 1 (flipPart J UA UB) = 0 := by
  unfold hs flipPart twoClusterFlip
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
  by_cases h : p = q
  · subst h
    simp
  · simp [Matrix.one_apply_ne h]

section Involutions

theorem combination_sq {U : Op A} (hU : U ∈ unitaryGroup (Config A) ℂ) (a : A) {n : Fin 3 → ℝ}
    (hn : ∑ μ, n μ ^ 2 = 1) :
    (∑ μ, (n μ : ℂ) • rotatedPauli U a μ) * (∑ μ, (n μ : ℂ) • rotatedPauli U a μ) = 1 := by
  have h1 : ∑ μ, (n μ : ℂ) • rotatedPauli U a μ
      = rotated U (onSite a (∑ μ, (n μ : ℂ) • pauli μ)) := by
    change _ = rotated U (onSiteLin a _)
    simp only [map_sum, map_smul, rotated_sum, rotated_smul]
    rfl
  rw [h1, ← rotated_mul hU, onSite_mul_same, pauli_combination_sq, hn, Complex.ofReal_one,
    one_smul, onSite_one]
  unfold rotated
  rw [mul_one, show Uᴴ * U = 1 from mem_unitaryGroup_iff'.1 hU]

theorem combination_isHermitian (U : Op A) (a : A) (n : Fin 3 → ℝ) :
    (∑ μ, (n μ : ℂ) • rotatedPauli U a μ).IsHermitian := by
  unfold Matrix.IsHermitian
  simp only [conjTranspose_sum, conjTranspose_smul, (rotatedPauli_isHermitian U a _).eq]
  simp

theorem pauliWitness_vecMulVec (UA : Op A) (UB : Op B) (a : A) (b : B) (x y : Fin 3 → ℝ) :
    pauliWitness UA UB a b (vecMulVec x y)
      = (∑ μ, (x μ : ℂ) • rotatedPauli UA a μ) ⊗ₖ (∑ ν, (y ν : ℂ) • rotatedPauli UB b ν) := by
  unfold pauliWitness
  ext p q
  simp only [Matrix.sum_apply, Matrix.smul_apply, kroneckerMap_apply, Finset.sum_mul_sum,
    vecMulVec_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  push_cast
  ring

theorem pauliWitness_unitary {UA : Op A} {UB : Op B} (hA : UA ∈ unitaryGroup (Config A) ℂ)
    (hB : UB ∈ unitaryGroup (Config B) ℂ) (a : A) (b : B) {x y : Fin 3 → ℝ}
    (hx : ∑ μ, x μ ^ 2 = 1) (hy : ∑ μ, y μ ^ 2 = 1) :
    pauliWitness UA UB a b (vecMulVec x y) ∈ unitaryGroup (Config A × Config B) ℂ := by
  rw [pauliWitness_vecMulVec]
  refine involution_unitary ?_ ?_
  · unfold Matrix.IsHermitian
    rw [conjTranspose_kronecker, (combination_isHermitian UA a x).eq,
      (combination_isHermitian UB b y).eq]
  · rw [← mul_kronecker_mul, combination_sq hA a hx, combination_sq hB b hy, one_kronecker_one]

theorem rotatedPauli_mul {U : Op A} (hU : U ∈ unitaryGroup (Config A) ℂ) (a : A) (μ ν : Fin 3) :
    rotatedPauli U a μ * rotatedPauli U a ν = rotated U (onSite a (pauli μ * pauli ν)) := by
  unfold rotatedPauli
  rw [← rotated_mul hU, onSite_mul_same]

/-- The multiplication table of the rotated Pauli matrices of one site. -/
theorem rotatedPauli_table {U : Op A} (hU : U ∈ unitaryGroup (Config A) ℂ) (c : A) :
    (∀ μ, rotatedPauli U c μ * rotatedPauli U c μ = 1) ∧
    rotatedPauli U c 0 * rotatedPauli U c 1 = Complex.I • rotatedPauli U c 2 ∧
    rotatedPauli U c 1 * rotatedPauli U c 0 = (-Complex.I) • rotatedPauli U c 2 ∧
    rotatedPauli U c 1 * rotatedPauli U c 2 = Complex.I • rotatedPauli U c 0 ∧
    rotatedPauli U c 2 * rotatedPauli U c 1 = (-Complex.I) • rotatedPauli U c 0 ∧
    rotatedPauli U c 2 * rotatedPauli U c 0 = Complex.I • rotatedPauli U c 1 ∧
    rotatedPauli U c 0 * rotatedPauli U c 2 = (-Complex.I) • rotatedPauli U c 1 := by
  have hs : ∀ (z : ℂ) (μ : Fin 3), rotated U (onSite c (z • pauli μ)) = z • rotatedPauli U c μ := by
    intro z μ
    change rotated U (onSiteLin c (z • pauli μ)) = _
    rw [map_smul, rotated_smul]
    rfl
  have e : ∀ {μ ν κ : Fin 3} {z : ℂ}, pauli μ * pauli ν = z • pauli κ →
      rotatedPauli U c μ * rotatedPauli U c ν = z • rotatedPauli U c κ := by
    intro μ ν κ z h
    rw [rotatedPauli_mul hU, h, hs]
  refine ⟨fun μ => ?_, e ?_, e ?_, e ?_, e ?_, e ?_, e ?_⟩
  · have h2 : pauli μ * pauli μ = 1 := by
      ext x y
      fin_cases μ <;> fin_cases x <;> fin_cases y <;>
        simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]
    rw [rotatedPauli_mul hU, h2, onSite_one]
    unfold rotated
    rw [mul_one, show Uᴴ * U = 1 from mem_unitaryGroup_iff'.1 hU]
  all_goals
    ext x y
    fin_cases x <;> fin_cases y <;> simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]

/-- The exchange operator is an involution: `(∑ σ^μ ⊗ σ^μ)² = 3 - 2 ∑ σ^μ ⊗ σ^μ`. -/
theorem pauliWitness_one_sq {UA : Op A} {UB : Op B} (hA : UA ∈ unitaryGroup (Config A) ℂ)
    (hB : UB ∈ unitaryGroup (Config B) ℂ) (a : A) (b : B) :
    pauliWitness UA UB a b 1 * pauliWitness UA UB a b 1
      = (3 : ℂ) • 1 - (2 : ℂ) • pauliWitness UA UB a b 1 := by
  have h1 : pauliWitness UA UB a b 1 = ∑ μ, rotatedPauli UA a μ ⊗ₖ rotatedPauli UB b μ := by
    unfold pauliWitness
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_eq_single μ (fun ν _ h => by rw [Matrix.one_apply_ne h.symm]; simp) (by simp)]
    simp
  obtain ⟨a0, a1, a2, a3, a4, a5, a6⟩ := rotatedPauli_table hA a
  obtain ⟨b0, b1, b2, b3, b4, b5, b6⟩ := rotatedPauli_table hB b
  rw [h1]
  simp only [Fin.sum_univ_three, add_mul, mul_add, ← mul_kronecker_mul, a0, a1, a2, a3, a4, a5, a6,
    b0, b1, b2, b3, b4, b5, b6, one_kronecker_one, smul_kronecker, kronecker_smul, smul_smul,
    Complex.I_mul_I, neg_mul, mul_neg, neg_neg]
  module

theorem pauliWitness_one_isHermitian (UA : Op A) (UB : Op B) (a : A) (b : B)
    (M : Matrix (Fin 3) (Fin 3) ℝ) : (pauliWitness UA UB a b M).IsHermitian := by
  unfold pauliWitness Matrix.IsHermitian
  simp only [conjTranspose_sum, conjTranspose_smul, conjTranspose_kronecker,
    (rotatedPauli_isHermitian _ _ _).eq]
  simp

theorem swapWitness_involution {UA : Op A} {UB : Op B} (hA : UA ∈ unitaryGroup (Config A) ℂ)
    (hB : UB ∈ unitaryGroup (Config B) ℂ) (a : A) (b : B) :
    (swapWitness UA UB a b).IsHermitian ∧ swapWitness UA UB a b * swapWitness UA UB a b = 1 := by
  rw [swapWitness_eq hA hB]
  constructor
  · unfold Matrix.IsHermitian
    rw [conjTranspose_add, conjTranspose_smul, conjTranspose_smul,
      (pauliWitness_one_isHermitian UA UB a b 1).eq, conjTranspose_one]
    simp
  · have h := pauliWitness_one_sq hA hB a b
    generalize pauliWitness UA UB a b 1 = X at h ⊢
    simp only [add_mul, mul_add, smul_mul_smul_comm, h, mul_one, one_mul]
    push_cast
    module

end Involutions

section Floor

/-- The trace-norm floor of the two-cluster part of a single bond. -/
theorem traceNorm_floor {UA : Op A} {UB : Op B} (hA : UA ∈ unitaryGroup (Config A) ℂ)
    (hB : UB ∈ unitaryGroup (Config B) ℂ) (a : A) (b : B) (J : ℝ) :
    |J| * max (1 / 8 * trace (gramProduct UA UB a b))
        (1 / 4 * singularValue (gramProduct UA UB a b) 0)
      ≤ 1 / (2 ^ Fintype.card A * 2 ^ Fintype.card B)
        * traceNorm (flipPart (singleBond a b J) UA UB) := by
  set K := gramProduct UA UB a b with hK
  set d : ℝ := 2 ^ Fintype.card A * 2 ^ Fintype.card B with hd
  have hd0 : 0 < d := by positivity
  have key : ∀ (W : Matrix (Config A × Config B) (Config A × Config B) ℂ) (c : ℝ),
      W ∈ unitaryGroup (Config A × Config B) ℂ →
      hs W (flipPart (singleBond a b J) UA UB) = ((d * (J * c) : ℝ) : ℂ) →
      |J| * c ≤ 1 / d * traceNorm (flipPart (singleBond a b J) UA UB) := by
    intro W c hW h
    have h1 := hs_le_traceNorm (unitary_contraction hW) (flipPart (singleBond a b J) UA UB)
    rw [h, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hd0, abs_mul] at h1
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hd0]
    have h2 : |J| * c ≤ |J| * |c| := mul_le_mul_of_nonneg_left (le_abs_self c) (abs_nonneg J)
    nlinarith
  rw [mul_max_of_nonneg _ _ (abs_nonneg J)]
  refine max_le ?_ ?_
  · obtain ⟨h1, h2⟩ := swapWitness_involution hA hB a b
    refine key (swapWitness UA UB a b) _ (involution_unitary h1 h2) ?_
    rw [swapWitness_eq hA hB]
    have h3 : ∀ X Y Z : Matrix (Config A × Config B) (Config A × Config B) ℂ,
        hs (X + Y) Z = hs X Z + hs Y Z := fun X Y Z => by
      simp only [hs_eq_trace, conjTranspose_add, Matrix.add_mul, trace_add]
    rw [h3, hs_smul_left, hs_smul_left, hs_one_flipPart, mul_zero, add_zero,
      hs_pauliWitness hA hB, ← Complex.ofReal_mul]
    congr 1
    have h4 : ∑ μ, ∑ ν, (1 : Matrix (Fin 3) (Fin 3) ℝ) μ ν * gramProduct UA UB a b μ ν
        = trace K := by
      rw [trace]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.sum_eq_single μ (fun ν _ h => by rw [Matrix.one_apply_ne h.symm, zero_mul])
        (by simp), Matrix.one_apply_eq, one_mul]
      rfl
    rw [h4]
    ring
  · let v := rightBasis K 0
    have hv : ‖v‖ = 1 := (rightBasis K).norm_eq_one 0
    have h1 : ‖toEuclideanLin K v‖ = singularValue K 0 := norm_rightBasis K 0
    rcases (singularValue_nonneg K 0).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero, mul_zero]
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _)
    · let x : Fin 3 → ℝ := fun μ => (toEuclideanLin K v) μ / singularValue K 0
      have hx : ∑ μ, x μ ^ 2 = 1 := by
        have h2 := EuclideanSpace.norm_sq_eq (toEuclideanLin K v)
        rw [h1] at h2
        simp only [x, div_pow, ← Finset.sum_div]
        rw [div_eq_one_iff_eq (by positivity), h2]
        exact Finset.sum_congr rfl fun μ _ => by rw [Real.norm_eq_abs, sq_abs]
      have hy : ∑ μ, v μ ^ 2 = 1 := by
        have h2 := EuclideanSpace.norm_sq_eq v
        rw [hv, one_pow] at h2
        rw [h2]
        exact Finset.sum_congr rfl fun μ _ => by rw [Real.norm_eq_abs, sq_abs]
      refine key _ _ (pauliWitness_unitary hA hB a b hx hy) ?_
      rw [hs_pauliWitness hA hB]
      congr 1
      have h3 : ∑ μ, ∑ ν, vecMulVec x v μ ν * gramProduct UA UB a b μ ν
          = singularValue K 0 := by
        have h4 : ∀ μ, ∑ ν, vecMulVec x v μ ν * K μ ν = x μ * (toEuclideanLin K v) μ := by
          intro μ
          have h5 : (toEuclideanLin K v) μ = ∑ ν, K μ ν * v ν := rfl
          rw [h5, Finset.mul_sum]
          exact Finset.sum_congr rfl fun ν _ => by rw [vecMulVec_apply]; ring
        rw [Finset.sum_congr rfl fun μ _ => h4 μ]
        have h6 : ∀ μ, x μ * (toEuclideanLin K v) μ = singularValue K 0 * x μ ^ 2 := by
          intro μ
          simp only [x]
          field_simp
        rw [Finset.sum_congr rfl fun μ _ => h6 μ, ← Finset.mul_sum, hx, mul_one]
      rw [h3]
      ring

/-- The first of the two bounds is at least `1/8`. -/
theorem gramProduct_trace_ge {UA : Op A} {UB : Op B} (hA : UA ∈ unitaryGroup (Config A) ℂ)
    (hB : UB ∈ unitaryGroup (Config B) ℂ) (a : A) (b : B) :
    1 ≤ trace (gramProduct UA UB a b) := by
  have h1 := trace_gram_le hA a
  have h2 := trace_gram_le hB b
  have h3 : 0 ≤ trace (gram UA a a * gram UB b b) := by
    have h4 := gram_quadratic (singleBond a b 1) UA UB
    have h5 : ∑ a', ∑ a'', ∑ b', ∑ b'', singleBond a b 1 a' b' * singleBond a b 1 a'' b''
        * trace (gram UA a' a'' * (gram UB b' b'')ᵀ) = trace (gram UA a a * (gram UB b b)ᵀ) := by
      rw [Finset.sum_eq_single a (fun a' _ h => by simp [singleBond, h]) (by simp),
        Finset.sum_eq_single a (fun a' _ h => by simp [singleBond, h]) (by simp),
        Finset.sum_eq_single b (fun a' _ h => by simp [singleBond, h]) (by simp),
        Finset.sum_eq_single b (fun a' _ h => by simp [singleBond, h]) (by simp)]
      simp [singleBond]
    have h6 : (gram UB b b)ᵀ = gram UB b b := by
      ext μ ν
      exact gram_symm UB b ν μ
    rw [h5, h6] at h4
    rw [h4]
    positivity
  unfold gramProduct
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, one_mul, one_mul, mul_one, trace_sub,
    trace_sub, trace_sub]
  have h7 : trace (1 : Matrix (Fin 3) (Fin 3) ℝ) = 3 := by simp
  rw [h7]
  linarith

end Floor

end SignFloor
