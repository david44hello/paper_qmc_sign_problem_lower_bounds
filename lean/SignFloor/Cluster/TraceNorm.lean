/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SignFloor.Cluster.Identity
public import SignFloor.Gibbs

/-!
# The trace norm of a complex matrix
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace SignFloor

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The matrix whose columns are the vectors of an orthonormal basis. -/
noncomputable def columnsC (b : OrthonormalBasis m ℂ (EuclideanSpace ℂ m)) : Matrix m m ℂ :=
  fun i k => b k i

theorem columnsC_mem (b : OrthonormalBasis m ℂ (EuclideanSpace ℂ m)) :
    columnsC b ∈ unitaryGroup m ℂ := by
  rw [mem_unitaryGroup_iff']
  ext k l
  have h := b.inner_eq_ite k l
  rw [PiLp.inner_apply] at h
  rw [Matrix.mul_apply, Matrix.one_apply, ← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [columnsC, star_apply, mul_comm]

/-- The singular value decomposition of a complex matrix. -/
theorem exists_svd_complex (X : Matrix m m ℂ) : ∃ P ∈ unitaryGroup m ℂ, ∃ Q ∈ unitaryGroup m ℂ,
    ∃ s : m → ℝ, (∀ i, 0 ≤ s i) ∧ X = P * diagonal (fun i => (s i : ℂ)) * Qᴴ ∧
      ∑ i, s i = traceNorm X := by
  set hH := isHermitian_conjTranspose_mul_self X
  have hpos : (Xᴴ * X).PosSemidef := posSemidef_conjTranspose_mul_self X
  let σ : m → ℝ := fun i => √(hH.eigenvalues i)
  have hσ : ∀ i, σ i ^ 2 = hH.eigenvalues i := fun i => Real.sq_sqrt (hpos.eigenvalues_nonneg i)
  let q := hH.eigenvectorBasis
  let y : m → EuclideanSpace ℂ m := fun i => WithLp.toLp 2 (X *ᵥ (q i))
  have hin : ∀ i j, inner ℂ (y i) (y j) = if i = j then ((σ i ^ 2 : ℝ) : ℂ) else 0 := by
    intro i j
    have h1 : inner ℂ (y i) (y j) = inner ℂ (q i) (WithLp.toLp 2 ((Xᴴ * X) *ᵥ (q j))) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      change (X *ᵥ (q j)) ⬝ᵥ star (X *ᵥ (q i)) = ((Xᴴ * X) *ᵥ (q j)) ⬝ᵥ star (q i : m → ℂ)
      rw [star_mulVec, dotProduct_comm, ← dotProduct_mulVec, mulVec_mulVec, dotProduct_comm]
    rw [h1, hH.mulVec_eigenvectorBasis j]
    have h2 : (WithLp.toLp 2 (hH.eigenvalues j • (q j : m → ℂ)) : EuclideanSpace ℂ m)
        = ((hH.eigenvalues j : ℝ) : ℂ) • q j := by
      ext k
      simp
    rw [h2, inner_smul_right, q.inner_eq_ite]
    split_ifs with h
    · subst h
      rw [hσ, mul_one]
    · rw [mul_zero]
  let S : Set m := {k | σ k ≠ 0}
  let w : m → EuclideanSpace ℂ m := fun k => ((σ k)⁻¹ : ℂ) • y k
  have hw : Orthonormal ℂ (S.domRestrict w) := by
    rw [orthonormal_iff_ite]
    rintro ⟨k, hk⟩ ⟨l, hl⟩
    have hk' : ((σ k : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk
    change inner ℂ (w k) (w l) = _
    simp only [w, inner_smul_left, inner_smul_right, hin, Subtype.mk.injEq]
    split_ifs with h
    · subst h
      simp only [map_inv₀, Complex.conj_ofReal, Complex.ofReal_pow]
      field_simp
    · simp
  obtain ⟨b, hb⟩ := hw.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have hA : ∀ k, y k = ((σ k : ℝ) : ℂ) • b k := by
    intro k
    by_cases hk : σ k = 0
    · rw [hk, Complex.ofReal_zero, zero_smul, ← inner_self_eq_zero (𝕜 := ℂ), hin]
      simp [hk]
    · rw [hb k hk]
      simp only [w, smul_smul]
      rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hk), one_smul]
  refine ⟨columnsC b, columnsC_mem b, columnsC q, columnsC_mem q, σ,
    fun i => Real.sqrt_nonneg _, ?_, rfl⟩
  have h1 : X * columnsC q = columnsC b * diagonal fun i => (σ i : ℂ) := by
    ext i k
    have h2 := congrArg (fun v : EuclideanSpace ℂ m => v i) (hA k)
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    simpa [y, mulVec, dotProduct, columnsC, mul_comm] using h2
  have h3 : columnsC q * (columnsC q)ᴴ = 1 := mem_unitaryGroup_iff.1 (columnsC_mem q)
  rw [← h1, mul_assoc, h3, mul_one]

/-- A matrix that does not increase the Euclidean norm. -/
def IsContraction (W : Matrix m m ℂ) : Prop :=
  ∀ v : m → ℂ, ∑ a, ‖(W *ᵥ v) a‖ ^ 2 ≤ ∑ a, ‖v a‖ ^ 2

omit [DecidableEq m] in
theorem sum_norm_sq (v : m → ℂ) : ((∑ a, ‖v a‖ ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ v := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem unitary_norm {W : Matrix m m ℂ} (hW : W ∈ unitaryGroup m ℂ) (v : m → ℂ) :
    ∑ a, ‖(W *ᵥ v) a‖ ^ 2 = ∑ a, ‖v a‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [sum_norm_sq, sum_norm_sq, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
    show Wᴴ * W = 1 from mem_unitaryGroup_iff'.1 hW, one_mulVec]

theorem unitary_contraction {W : Matrix m m ℂ} (hW : W ∈ unitaryGroup m ℂ) : IsContraction W :=
  fun v => (unitary_norm hW v).le

theorem contraction_diag_le {W P Q : Matrix m m ℂ} (hW : IsContraction W)
    (hP : P ∈ unitaryGroup m ℂ) (hQ : Q ∈ unitaryGroup m ℂ) (i : m) : ‖(Pᴴ * W * Q) i i‖ ≤ 1 := by
  have hP' : Pᴴ ∈ unitaryGroup m ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
    exact mem_unitaryGroup_iff'.1 hP
  have h1 : ∑ a, ‖(Pᴴ * W * Q) a i‖ ^ 2 ≤ 1 := by
    have h2 : ∀ a, (Pᴴ * W * Q) a i = (Pᴴ *ᵥ (W *ᵥ (Q *ᵥ Pi.single i 1))) a := by
      intro a
      rw [mulVec_mulVec, mulVec_mulVec, mulVec_single_one]
      rfl
    simp only [h2]
    rw [unitary_norm hP']
    refine (hW _).trans ?_
    rw [unitary_norm hQ]
    refine le_of_eq ?_
    rw [Finset.sum_eq_single i (fun j _ h => by simp [h]) (by simp)]
    simp
  have h3 := Finset.single_le_sum (f := fun a => ‖(Pᴴ * W * Q) a i‖ ^ 2)
    (fun a _ => sq_nonneg _) (Finset.mem_univ i)
  have h4 : ‖(Pᴴ * W * Q) i i‖ ^ 2 ≤ 1 ^ 2 := by
    rw [one_pow]
    exact h3.trans h1
  exact le_of_sq_le_sq h4 zero_le_one

/-- Duality: a contraction pairs with `X` to at most the trace norm. -/
theorem hs_le_traceNorm {W : Matrix m m ℂ} (hW : IsContraction W) (X : Matrix m m ℂ) :
    ‖hs W X‖ ≤ traceNorm X := by
  obtain ⟨P, hP, Q, hQ, s, hs0, hX, hsum⟩ := exists_svd_complex X
  have h1 : hs X W = ∑ i, (s i : ℂ) * (Pᴴ * W * Q) i i := by
    rw [hs_eq_trace]
    conv_lhs => rw [hX]
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc,
      trace_mul_comm, diagonal_conjTranspose, mul_assoc, trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [diag_apply, mul_assoc, diagonal_mul, mul_assoc]
    simp
  have h2 : ‖hs W X‖ = ‖hs X W‖ := by
    have h3 : hs W X = star (hs X W) := by
      rw [hs_eq_trace, hs_eq_trace, ← trace_conjTranspose, conjTranspose_mul,
        conjTranspose_conjTranspose]
    rw [h3, norm_star]
  rw [h2, h1, ← hsum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hs0 i)]
  exact mul_le_of_le_one_right (hs0 i) (contraction_diag_le hW hP hQ i)

/-- Some unitary matrix pairs with `X` to the trace norm. -/
theorem exists_hs_eq_traceNorm (X : Matrix m m ℂ) :
    ∃ W ∈ unitaryGroup m ℂ, hs W X = (traceNorm X : ℂ) := by
  obtain ⟨P, hP, Q, hQ, s, hs0, hX, hsum⟩ := exists_svd_complex X
  have hQ' : Qᴴ ∈ unitaryGroup m ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
    exact mem_unitaryGroup_iff'.1 hQ
  refine ⟨P * Qᴴ, mul_mem hP hQ', ?_⟩
  have h1 : (P * Qᴴ)ᴴ * X = Q * diagonal (fun i => (s i : ℂ)) * Qᴴ := by
    conv_lhs => rw [hX]
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
    calc Q * Pᴴ * (P * diagonal (fun i => (s i : ℂ)) * Qᴴ)
        = Q * (Pᴴ * P) * diagonal (fun i => (s i : ℂ)) * Qᴴ := by simp only [mul_assoc]
      _ = _ := by rw [show Pᴴ * P = 1 from mem_unitaryGroup_iff'.1 hP, mul_one]
  rw [hs_eq_trace, h1, ← hsum]
  exact trace_ofEigen hQ s

/-- The trace norm is at most the sum of the moduli of the entries. -/
theorem traceNorm_le_entryNorm (X : Matrix m m ℂ) : traceNorm X ≤ entryNorm X := by
  obtain ⟨W, hW, h⟩ := exists_hs_eq_traceNorm X
  have h1 : traceNorm X = (hs W X).re := by rw [h, Complex.ofReal_re]
  rw [h1]
  refine (Complex.re_le_norm _).trans ?_
  unfold hs entryNorm
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  rw [norm_mul, Complex.norm_conj]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  have h2 := Finset.single_le_sum (f := fun j => ‖W p j‖ ^ 2) (fun j _ => sq_nonneg _)
    (Finset.mem_univ q)
  rw [unitary_row hW p] at h2
  exact le_of_sq_le_sq (by rw [one_pow]; exact h2) zero_le_one

/-- If `X = W T` with `W` unitary and `T` positive semidefinite, the trace norm is the trace of
`T`. -/
theorem traceNorm_polar {X W T : Matrix m m ℂ} (hW : W ∈ unitaryGroup m ℂ) (hT : T.PosSemidef)
    (hX : X = W * T) : traceNorm X = (trace T).re := by
  apply le_antisymm
  · obtain ⟨V, hV, h⟩ := exists_hs_eq_traceNorm X
    obtain ⟨U, hU, hTU⟩ := exists_ofEigen hT.isHermitian
    have h1 : traceNorm X = (hs V X).re := by rw [h, Complex.ofReal_re]
    have h2 : hs V X = ∑ i, (hT.isHermitian.eigenvalues i : ℂ) * (Uᴴ * (Vᴴ * W) * U) i i := by
      rw [hs_eq_trace, hX]
      conv_lhs => rw [hTU]
      unfold ofEigen
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc, trace_mul_comm, trace]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [diag_apply, ← mul_assoc, mul_diagonal, mul_comm]
      simp only [mul_assoc]
    have h3 : trace T = ((∑ i, hT.isHermitian.eigenvalues i : ℝ) : ℂ) := by
      conv_lhs => rw [hTU]
      exact trace_ofEigen hU _
    have hVW : IsContraction (Vᴴ * W) := unitary_contraction (mul_mem (by
      rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
      exact mem_unitaryGroup_iff'.1 hV) hW)
    rw [h1, h2, h3, Complex.ofReal_re]
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hT.eigenvalues_nonneg i)]
    exact mul_le_of_le_one_right (hT.eigenvalues_nonneg i) (contraction_diag_le hVW hU hU i)
  · have h1 := hs_le_traceNorm (unitary_contraction hW) X
    have h2 : hs W X = trace T := by
      rw [hs_eq_trace, hX, ← mul_assoc, show Wᴴ * W = 1 from mem_unitaryGroup_iff'.1 hW, one_mul]
    rw [h2] at h1
    exact (Complex.re_le_norm _).trans h1

/-- A Hermitian matrix with square one is unitary. -/
theorem involution_unitary {W : Matrix m m ℂ} (hW : W.IsHermitian) (h : W * W = 1) :
    W ∈ unitaryGroup m ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, hW.eq]
  exact h

end SignFloor
