/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SignFloor.Cluster.Multiplicity

/-!
# One bond between a dimer in the Fourier basis and a dimer in the computational basis
-/

@[expose] public section

open Matrix
open scoped Kronecker

namespace SignFloor

theorem rotatedLowering_dft (a : Fin 2) :
    rotatedLowering dftBasis a = pairOp (dftLowering a) := by
  unfold rotatedLowering
  rw [onSite_eq_pairOp]
  unfold dftBasis
  rw [rotated_pairOp, offDiag_pairOp, offDiag_dft_lowering]

/-- The partial isometry `|0⟩⟨1|` at one site. -/
theorem raising_relations (b : Fin 2) :
    let P : Op (Fin 2) := onSite b loweringᴴ
    Pᴴ = onSite b lowering ∧ P * P = 0 ∧ P * Pᴴ + Pᴴ * P = 1 ∧ P * Pᴴ * P = P ∧ trace P = 0 := by
  intro P
  have h1 : Pᴴ = onSite b lowering := by
    simp only [P]
    rw [onSite_conjTranspose, conjTranspose_conjTranspose]
  have hL : loweringᴴ = !![0, 1; 0, 0] := by
    ext x y
    fin_cases x <;> fin_cases y <;> simp [lowering]
  have m0 : loweringᴴ * loweringᴴ = 0 := by
    ext x y
    fin_cases x <;> fin_cases y <;> simp [lowering, Matrix.mul_apply, Fin.sum_univ_two]
  have m1 : loweringᴴ * lowering + lowering * loweringᴴ = 1 := by
    rw [hL]
    ext x y
    fin_cases x <;> fin_cases y <;> simp [lowering]
  have m2 : loweringᴴ * lowering * loweringᴴ = loweringᴴ := by
    rw [hL]
    ext x y
    fin_cases x <;> fin_cases y <;> simp [lowering]
  refine ⟨h1, ?_, ?_, ?_, ?_⟩
  · simp only [P]
    rw [onSite_mul_same, m0]
    exact map_zero (onSiteLin b)
  · rw [h1]
    simp only [P]
    rw [onSite_mul_same, onSite_mul_same]
    have h := map_add (onSiteLin b) (loweringᴴ * lowering) (lowering * loweringᴴ)
    rw [m1] at h
    exact h.symm.trans (onSite_one b)
  · rw [h1]
    simp only [P]
    rw [onSite_mul_same, onSite_mul_same, m2]
  · have h := trace_onSite b loweringᴴ
    have h2 : trace loweringᴴ = 0 := by simp [lowering, trace_fin_two]
    rw [h2, mul_zero] at h
    exact (mul_eq_zero.1 h).resolve_right two_ne_zero

/-- The algebraic relations of the bond `h` in the Fourier basis: it is Hermitian, a cubic
polynomial in `h²` vanishes, and its first four moments are known. -/
theorem dft_bond_moments (a b : Fin 2) (J : ℝ) :
    let X := flipPart (singleBond a b J) dftBasis (1 : Op (Fin 2))
    X.IsHermitian ∧
    X * X * (X * X - ((5 / 36 * J ^ 2 : ℝ) : ℂ) • 1)
      * (X * X - ((2 / 36 * J ^ 2 : ℝ) : ℂ) • 1) = 0 ∧
    trace X = 0 ∧ trace (X * X * X) = 0 ∧ trace (X * X) = ((4 / 3 * J ^ 2 : ℝ) : ℂ) ∧
    trace (X * X * (X * X)) = ((1 / 6 * J ^ 4 : ℝ) : ℂ) := by
  intro X
  let N : Op (Fin 2) := pairOp (dftLowering a)
  let P : Op (Fin 2) := onSite b loweringᴴ
  obtain ⟨p0, p1, p2, p3, p4⟩ := raising_relations b
  have hX : X = ((J / 2 : ℝ) : ℂ) • (N ⊗ₖ P + Nᴴ ⊗ₖ Pᴴ) := by
    simp only [X]
    rw [flipPart_lowering, rotatedLowering_dft, ← p0]
  have hN : Nᴴ * N = pairOp (dftSquare a) := by
    simp only [N]
    rw [pairOp_conjTranspose, pairOp_mul, dftLowering_sq]
  have hs : ∀ (c : ℂ) (M : Matrix (Fin 4) (Fin 4) ℂ), pairOp (c • M) = c • pairOp M :=
    fun _ _ => rfl
  have hsub : ∀ M M' : Matrix (Fin 4) (Fin 4) ℂ, pairOp (M - M') = pairOp M - pairOp M' :=
    fun _ _ => rfl
  have hc : Nᴴ * N * (Nᴴ * N - ((5 / 9 : ℝ) : ℂ) • 1) * (Nᴴ * N - ((2 / 9 : ℝ) : ℂ) • 1) = 0 := by
    rw [hN, ← pairOp_one, ← hs, ← hs, ← hsub, ← hsub, pairOp_mul, pairOp_mul]
    have h : dftSquare a * (dftSquare a - ((5 / 9 : ℝ) : ℂ) • 1)
        * (dftSquare a - ((2 / 9 : ℝ) : ℂ) • 1) = 0 := by
      have h1 : dftSquare a * (dftSquare a - ((5 / 9 : ℝ) : ℂ) • 1)
          = (-(2 / 27) : ℂ) • dftProjection := by
        rw [mul_sub, dftSquare_sq, mul_smul_comm, mul_one]
        push_cast
        module
      rw [h1, smul_mul_assoc, mul_sub, dftProjection_mul, mul_smul_comm, mul_one]
      push_cast
      rw [sub_self, smul_zero]
    rw [h]
    rfl
  obtain ⟨k2, k3, k4, k5⟩ := ladder_square N P (J / 2) p1 p2 p3
  rw [← hX] at k2 k3 k4 k5
  have t1 : trace (Nᴴ * N) = 4 / 3 := by rw [hN, trace_pairOp, trace_dftSquare]
  have t2 : trace (Nᴴ * N * (Nᴴ * N)) = 2 / 3 := by
    rw [hN, pairOp_mul, trace_pairOp, dftSquare_sq, trace_sub, trace_smul, trace_smul,
      trace_dftSquare, trace_dftProjection]
    norm_num
  have t3 : trace (N * Nᴴ) = 4 / 3 := by rw [trace_mul_comm, t1]
  have t4 : trace (N * Nᴴ * (N * Nᴴ)) = 2 / 3 := by
    rw [← t2, mul_assoc, trace_mul_comm]
    simp only [mul_assoc]
  have tP : trace (P * Pᴴ) + trace (Pᴴ * P) = 4 := by
    rw [← trace_add, p2, trace_one]
    simp
  have tP' : trace Pᴴ = 0 := by rw [trace_conjTranspose, p4, star_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Matrix.IsHermitian
    rw [hX, conjTranspose_smul, conjTranspose_add, conjTranspose_kronecker,
      conjTranspose_kronecker, conjTranspose_conjTranspose, conjTranspose_conjTranspose, add_comm]
    simp
  · have h := k5 (5 / 9) (2 / 9) hc
    have e1 : (J / 2) ^ 2 * (5 / 9) = 5 / 36 * J ^ 2 := by ring
    have e2 : (J / 2) ^ 2 * (2 / 9) = 2 / 36 * J ^ 2 := by ring
    rwa [e1, e2] at h
  · rw [hX, trace_smul, trace_add, trace_kronecker, trace_kronecker, tP', p4]
    simp
  · rw [k3, trace_smul, trace_add, trace_kronecker, trace_kronecker, tP', p4]
    simp
  · rw [k2, trace_smul, trace_add, trace_kronecker, trace_kronecker, t1, t3, ← mul_add, tP]
    push_cast
    rw [smul_eq_mul]
    ring
  · rw [k4, trace_smul, trace_add, trace_kronecker, trace_kronecker, t2, t4, ← mul_add, tP]
    push_cast
    rw [smul_eq_mul]
    ring

theorem dft_values (J : ℝ) : (√5 / 6 * |J|) ^ 2 = 5 / 36 * J ^ 2 ∧
    (√2 / 6 * |J|) ^ 2 = 2 / 36 * J ^ 2 := by
  constructor
  · rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num), sq_abs]
    norm_num
  · rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num), sq_abs]
    norm_num

/-- The eigenvalues of the bond in the Fourier basis with their multiplicities. -/
theorem dft_bond_eigenvalues (a b : Fin 2) {J : ℝ} (hJ : J ≠ 0)
    (h : (flipPart (singleBond a b J) dftBasis (1 : Op (Fin 2))).IsHermitian) :
    (Finset.univ.filter fun i => h.eigenvalues i = √5 / 6 * |J|).card = 4 ∧
    (Finset.univ.filter fun i => h.eigenvalues i = -(√5 / 6 * |J|)).card = 4 ∧
    (Finset.univ.filter fun i => h.eigenvalues i = √2 / 6 * |J|).card = 2 ∧
    (Finset.univ.filter fun i => h.eigenvalues i = -(√2 / 6 * |J|)).card = 2 ∧
    ∀ i, h.eigenvalues i ≠ 0 → h.eigenvalues i = √5 / 6 * |J| ∨
      h.eigenvalues i = -(√5 / 6 * |J|) ∨ h.eigenvalues i = √2 / 6 * |J| ∨
      h.eigenvalues i = -(√2 / 6 * |J|) := by
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := dft_bond_moments a b J
  obtain ⟨v1, v2⟩ := dft_values J
  have hJ' : 0 < |J| := abs_pos.2 hJ
  have s5 : (0 : ℝ) < √5 := by positivity
  have s2 : (0 : ℝ) < √2 := by positivity
  have hlt : √2 < √5 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hne : √5 / 6 * |J| ≠ √2 / 6 * |J| := by
    intro h0
    have := mul_right_cancel₀ hJ'.ne' h0
    linarith
  refine eigenvalue_count h (by positivity) (by positivity) hne ?_ h2 h3 ?_ ?_
  · rw [v1, v2]
    exact h1
  · rw [h4, v1, v2]
    congr 1
    push_cast
    ring
  · have e : ∀ x : ℝ, x ^ 4 = (x ^ 2) ^ 2 := fun x => by ring
    rw [h5, e (√5 / 6 * |J|), e (√2 / 6 * |J|), v1, v2]
    congr 1
    push_cast
    ring

theorem traceNorm_nonneg {m : Type*} [Fintype m] [DecidableEq m] (X : Matrix m m ℂ) :
    0 ≤ traceNorm X := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

/-- The trace norm of the bond in the Fourier basis. -/
theorem dft_bond_traceNorm (a b : Fin 2) (J : ℝ) :
    1 / 16 * traceNorm (flipPart (singleBond a b J) dftBasis (1 : Op (Fin 2)))
      = (2 * √5 + √2) / 24 * |J| := by
  obtain ⟨h0, h1, -, -, h4, h5⟩ := dft_bond_moments a b J
  set X := flipPart (singleBond a b J) dftBasis (1 : Op (Fin 2))
  rcases eq_or_ne J 0 with hJ | hJ
  · have hX : X = 0 := by
      simp only [X]
      rw [flipPart_single, hJ]
      simp
    have h6 : traceNorm X ≤ 0 := by
      refine (traceNorm_le_entryNorm X).trans (le_of_eq ?_)
      rw [hX]
      simp [entryNorm]
    rw [le_antisymm h6 (traceNorm_nonneg X), hJ]
    simp
  · obtain ⟨v1, v2⟩ := dft_values J
    have hJ' : 0 < |J| := abs_pos.2 hJ
    set p := √5 / 6 * |J| with hp
    set q := √2 / 6 * |J| with hq
    have p0 : 0 < p := by positivity
    have q0 : 0 < q := by positivity
    have e4 : ∀ x : ℝ, x ^ 4 = (x ^ 2) ^ 2 := fun x => by ring
    have a1 : (p ^ 2 + p * q + q ^ 2) / (p * q * (p + q)) * p ^ 2
        + -(1 / (p * q * (p + q))) * p ^ 4 = p := by
      field_simp
      ring
    have a2 : (p ^ 2 + p * q + q ^ 2) / (p * q * (p + q)) * q ^ 2
        + -(1 / (p * q * (p + q))) * q ^ 4 = q := by
      field_simp
      ring
    have hXX : Xᴴ * X = X * X := by rw [h0.eq]
    have key := traceNorm_of_cubic X p0.le q0.le (by rw [hXX, v1, v2]; exact h1) a1 a2
    rw [hXX, h4, h5, Complex.ofReal_re, Complex.ofReal_re] at key
    have m2 : 4 / 3 * J ^ 2 = 8 * p ^ 2 + 4 * q ^ 2 := by
      rw [v1, v2]
      ring
    have m4 : 1 / 6 * J ^ 4 = 8 * p ^ 4 + 4 * q ^ 4 := by
      rw [e4 p, e4 q, v1, v2]
      ring
    have h7 : traceNorm X = 8 * p + 4 * q := by
      rw [key, m2, m4]
      linear_combination 8 * a1 + 4 * a2
    rw [h7, hp, hq]
    ring

/-- The value in the Fourier basis is below the value `1/4` of the controlled bases. -/
theorem dft_value_lt {J : ℝ} (hJ : J ≠ 0) : (2 * √5 + √2) / 24 * |J| < 1 / 4 * |J| := by
  have hJ' : 0 < |J| := abs_pos.2 hJ
  have s5 : √5 < 9 / 4 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have s2 : √2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  refine mul_lt_mul_of_pos_right ?_ hJ'
  linarith

end SignFloor
