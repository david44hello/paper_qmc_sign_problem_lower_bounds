/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SignFloor.Cluster.FourierSpectrum

/-!
# Eigenvalue multiplicities and the trace norm of one bond in the Fourier basis
-/

@[expose] public section

open Matrix
open scoped Kronecker ComplexOrder

namespace SignFloor

section Counting

variable {m : Type*} [Fintype m] [DecidableEq m]

theorem ofEigen_mul {V : Matrix m m ℂ} (hV : V ∈ unitaryGroup m ℂ) (d e : m → ℝ) :
    ofEigen V d * ofEigen V e = ofEigen V fun i => d i * e i := by
  have hVV : Vᴴ * V = 1 := mem_unitaryGroup_iff'.1 hV
  unfold ofEigen
  calc V * diagonal (fun i => (d i : ℂ)) * Vᴴ * (V * diagonal (fun i => (e i : ℂ)) * Vᴴ)
      = V * (diagonal (fun i => (d i : ℂ)) * (Vᴴ * V) * diagonal fun i => (e i : ℂ)) * Vᴴ := by
        simp only [mul_assoc]
    _ = _ := by
        rw [hVV, mul_one, diagonal_mul_diagonal]
        push_cast
        rfl

/-- The eigenvalues of a Hermitian matrix are roots of every cubic polynomial in its square that
vanishes on the matrix. -/
theorem eigenvalue_root {X : Matrix m m ℂ} (hX : X.IsHermitian) {α β : ℝ}
    (h : X * X * (X * X - (α : ℂ) • 1) * (X * X - (β : ℂ) • 1) = 0) (i : m) :
    hX.eigenvalues i ^ 2 * (hX.eigenvalues i ^ 2 - α) * (hX.eigenvalues i ^ 2 - β) = 0 := by
  set c := hX.eigenvalues i
  let v : m → ℂ := hX.eigenvectorBasis i
  have hv : v ≠ 0 := fun h0 => hX.eigenvectorBasis.orthonormal.ne_zero i (by
    apply WithLp.ofLp_injective 2
    exact h0)
  have h1 : X *ᵥ v = (c : ℂ) • v := by
    have h2 := hX.mulVec_eigenvectorBasis i
    rw [h2]
    funext k
    simp [v, c]
  have h2 : (X * X) *ᵥ v = ((c ^ 2 : ℝ) : ℂ) • v := by
    rw [← mulVec_mulVec, h1, mulVec_smul, h1, smul_smul]
    congr 1
    push_cast
    ring
  have h3 : ∀ γ : ℝ, (X * X - (γ : ℂ) • 1) *ᵥ v = ((c ^ 2 - γ : ℝ) : ℂ) • v := by
    intro γ
    rw [sub_mulVec, h2, smul_mulVec, one_mulVec, ← sub_smul]
    push_cast
    rfl
  have h4 : (X * X * (X * X - (α : ℂ) • 1) * (X * X - (β : ℂ) • 1)) *ᵥ v
      = ((c ^ 2 * (c ^ 2 - α) * (c ^ 2 - β) : ℝ) : ℂ) • v := by
    rw [← mulVec_mulVec, h3, mulVec_smul, ← mulVec_mulVec, h3, mulVec_smul, h2, smul_smul,
      smul_smul]
    congr 1
    push_cast
    ring
  rw [h, zero_mulVec] at h4
  rcases smul_eq_zero.1 h4.symm with h5 | h5
  · exact_mod_cast h5
  · exact absurd h5 hv

/-- A Hermitian matrix whose squares of eigenvalues can only be `0`, `p²` and `q²`, whose first and
third moments vanish and whose second and fourth moments are `2 k p² + 2 l q²` and `2 k p⁴ + 2 l q⁴`
has the eigenvalues `±p` with multiplicity `k` and `±q` with multiplicity `l`. -/
theorem eigenvalue_count {X : Matrix m m ℂ} (hX : X.IsHermitian) {p q : ℝ} (hp : 0 < p)
    (hq : 0 < q) (hpq : p ≠ q) {k l : ℕ}
    (h : X * X * (X * X - ((p ^ 2 : ℝ) : ℂ) • 1) * (X * X - ((q ^ 2 : ℝ) : ℂ) • 1) = 0)
    (t1 : trace X = 0) (t3 : trace (X * X * X) = 0)
    (t2 : trace (X * X) = ((2 * k * p ^ 2 + 2 * l * q ^ 2 : ℝ) : ℂ))
    (t4 : trace (X * X * (X * X)) = ((2 * k * p ^ 4 + 2 * l * q ^ 4 : ℝ) : ℂ)) :
    (Finset.univ.filter fun i => hX.eigenvalues i = p).card = k ∧
    (Finset.univ.filter fun i => hX.eigenvalues i = -p).card = k ∧
    (Finset.univ.filter fun i => hX.eigenvalues i = q).card = l ∧
    (Finset.univ.filter fun i => hX.eigenvalues i = -q).card = l ∧
    ∀ i, hX.eigenvalues i ≠ 0 → hX.eigenvalues i = p ∨ hX.eigenvalues i = -p ∨
      hX.eigenvalues i = q ∨ hX.eigenvalues i = -q := by
  have hroot : ∀ i, hX.eigenvalues i ≠ 0 → hX.eigenvalues i = p ∨ hX.eigenvalues i = -p ∨
      hX.eigenvalues i = q ∨ hX.eigenvalues i = -q := by
    intro i hi
    have h1 := eigenvalue_root hX h i
    rcases mul_eq_zero.1 h1 with h2 | h2
    · rcases mul_eq_zero.1 h2 with h3 | h3
      · exact absurd (pow_eq_zero_iff two_ne_zero |>.1 h3) hi
      · rcases sq_eq_sq_iff_eq_or_eq_neg.1 (sub_eq_zero.1 h3) with h4 | h4
        · exact Or.inl h4
        · exact Or.inr (Or.inl h4)
    · rcases sq_eq_sq_iff_eq_or_eq_neg.1 (sub_eq_zero.1 h2) with h4 | h4
      · exact Or.inr (Or.inr (Or.inl h4))
      · exact Or.inr (Or.inr (Or.inr h4))
  obtain ⟨V, hV, hE⟩ := exists_ofEigen hX
  set μ := hX.eigenvalues with hμ
  set np := (Finset.univ.filter fun i => μ i = p).card with hnp
  set nm := (Finset.univ.filter fun i => μ i = -p).card with hnm
  set lp := (Finset.univ.filter fun i => μ i = q).card with hlp
  set lm := (Finset.univ.filter fun i => μ i = -q).card with hlm
  have hsum : ∀ f : ℝ → ℝ, f 0 = 0 →
      ∑ i, f (μ i) = np * f p + nm * f (-p) + lp * f q + lm * f (-q) := by
    intro f f0
    have e : ∀ c : ℝ, ((Finset.univ.filter fun i => μ i = c).card : ℝ) * f c
        = ∑ i, if μ i = c then f c else 0 := by
      intro c
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hnp, hnm, hlp, hlm, e, e, e, e, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have n1 : p ≠ -p := by linarith
    have n2 : q ≠ -q := by linarith
    have n3 : p ≠ -q := by linarith
    have n4 : q ≠ -p := by linarith
    have n5 : -p ≠ -q := fun h => hpq (neg_injective h)
    by_cases hi : μ i = 0
    · have z1 : (0 : ℝ) ≠ p := hp.ne
      have z2 : (0 : ℝ) ≠ q := hq.ne
      have z3 : (0 : ℝ) ≠ -p := by linarith
      have z4 : (0 : ℝ) ≠ -q := by linarith
      simp [hi, f0, z1, z2, z3, z4]
    · rcases hroot i hi with h1 | h1 | h1 | h1
      · simp [h1, n1, n3, hpq]
      · simp [h1, n1.symm, n4.symm, n5]
      · simp [h1, n2, n4, hpq.symm]
      · simp [h1, n2.symm, n3.symm, n5.symm]
  have m1 : ∑ i, μ i = 0 := by
    have h1 := trace_ofEigen hV μ
    rw [← hE, t1] at h1
    exact_mod_cast h1.symm
  have m2 : ∑ i, μ i ^ 2 = 2 * k * p ^ 2 + 2 * l * q ^ 2 := by
    have h1 := trace_ofEigen hV fun i => μ i * μ i
    rw [← ofEigen_mul hV, ← hE, t2] at h1
    simp only [sq]
    simp only [sq] at h1
    exact_mod_cast h1.symm
  have m3 : ∑ i, μ i ^ 3 = 0 := by
    have h1 := trace_ofEigen hV fun i => μ i * μ i * μ i
    rw [← ofEigen_mul hV, ← ofEigen_mul hV, ← hE, t3] at h1
    simp only [pow_succ, pow_zero, one_mul]
    exact_mod_cast h1.symm
  have m4 : ∑ i, μ i ^ 4 = 2 * k * p ^ 4 + 2 * l * q ^ 4 := by
    have h1 := trace_ofEigen hV fun i => μ i * μ i * (μ i * μ i)
    rw [← ofEigen_mul hV (fun i => μ i * μ i), ← ofEigen_mul hV, ← hE, t4] at h1
    have h2 : ∀ i, μ i ^ 4 = μ i * μ i * (μ i * μ i) := fun i => by ring
    simp only [h2]
    exact_mod_cast h1.symm
  rw [hsum (fun x => x) rfl] at m1
  rw [hsum (fun x => x ^ 2) (by norm_num)] at m2
  rw [hsum (fun x => x ^ 3) (by norm_num)] at m3
  rw [hsum (fun x => x ^ 4) (by norm_num)] at m4
  have hd : p ^ 2 - q ^ 2 ≠ 0 := by
    intro h0
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (sub_eq_zero.1 h0) with h1 | h1
    · exact hpq h1
    · linarith
  have c1 : (np : ℝ) = nm := by
    have h1 : p * (p ^ 2 - q ^ 2) * ((np : ℝ) - nm) = 0 := by linear_combination m3 - q ^ 2 * m1
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact absurd h2 (mul_ne_zero hp.ne' hd)
    · linarith
  have c2 : (lp : ℝ) = lm := by
    have h1 : q * ((lp : ℝ) - lm) = 0 := by linear_combination m1 - p * c1
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact absurd h2 hq.ne'
    · linarith
  have c3 : (np : ℝ) = k := by
    have h1 : p ^ 2 * (p ^ 2 - q ^ 2) * ((np : ℝ) - k) = 0 := by
      linear_combination (m4 - q ^ 2 * m2) / 2 + p ^ 2 * (p ^ 2 - q ^ 2) / 2 * c1
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact absurd h2 (mul_ne_zero (by positivity) hd)
    · linarith
  have c4 : (lp : ℝ) = l := by
    have h1 : q ^ 2 * ((lp : ℝ) - l) = 0 := by
      linear_combination m2 / 2 + p ^ 2 / 2 * c1 + q ^ 2 / 2 * c2 - p ^ 2 * c3
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact absurd h2 (by positivity)
    · linarith
  refine ⟨by exact_mod_cast c3, by exact_mod_cast c1.symm.trans c3, by exact_mod_cast c4,
    by exact_mod_cast c2.symm.trans c4, hroot⟩

end Counting

section Bond

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- The off-diagonal part of the lowering operator of a site in a rotated basis. -/
noncomputable def rotatedLowering (U : Op A) (a : A) : Op A :=
  offDiag (rotated U (onSite a lowering))

theorem offDiag_apply {n : Type*} [DecidableEq n] (X : Matrix n n ℂ) (p q : n) :
    offDiag X p q = if p = q then 0 else X p q := rfl

theorem offDiag_add {n : Type*} [DecidableEq n] (X Y : Matrix n n ℂ) :
    offDiag (X + Y) = offDiag X + offDiag Y := by
  ext p q
  simp only [Matrix.add_apply, offDiag_apply]
  split_ifs <;> simp

theorem offDiag_smul {n : Type*} [DecidableEq n] (c : ℂ) (X : Matrix n n ℂ) :
    offDiag (c • X) = c • offDiag X := by
  ext p q
  simp only [Matrix.smul_apply, offDiag_apply]
  split_ifs <;> simp

theorem offDiag_conjTranspose {n : Type*} [DecidableEq n] (X : Matrix n n ℂ) :
    offDiag Xᴴ = (offDiag X)ᴴ := by
  ext p q
  simp only [conjTranspose_apply, offDiag_apply, eq_comm (a := q)]
  split_ifs <;> simp

theorem onSite_conjTranspose (a : A) (x : Matrix (Fin 2) (Fin 2) ℂ) :
    (onSite a x)ᴴ = onSite a xᴴ := by
  unfold onSite
  rw [tensor_conjTranspose]
  congr 1
  funext k
  by_cases hk : k = a
  · subst hk
    simp
  · simp [Pi.mulSingle_eq_of_ne hk]

theorem rotated_conjTranspose {n : Type*} [Fintype n] (U H : Matrix n n ℂ) :
    (rotated U H)ᴴ = rotated U Hᴴ := by
  unfold rotated
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc]

/-- The off-diagonal parts of the rotated Pauli matrices in terms of the lowering operator. -/
theorem offDiag_pauli_lowering (U : Op A) (a : A) :
    offDiag (rotatedPauli U a 0) = rotatedLowering U a + (rotatedLowering U a)ᴴ ∧
    offDiag (rotatedPauli U a 1)
      = Complex.I • rotatedLowering U a - Complex.I • (rotatedLowering U a)ᴴ := by
  have hp : pauli 0 = lowering + loweringᴴ := by
    ext x y
    fin_cases x <;> fin_cases y <;> simp [pauli, lowering]
  have hq : pauli 1 = Complex.I • lowering + (-Complex.I) • loweringᴴ := by
    ext x y
    fin_cases x <;> fin_cases y <;> simp [pauli, lowering]
  have hlin : ∀ (c d : ℂ), rotated U (onSite a (c • lowering + d • loweringᴴ))
      = c • rotated U (onSite a lowering) + d • (rotated U (onSite a lowering))ᴴ := by
    intro c d
    change rotated U (onSiteLin a _) = _
    rw [map_add, map_smul, map_smul, rotated_add, rotated_smul, rotated_smul,
      rotated_conjTranspose, onSite_conjTranspose]
    rfl
  unfold rotatedPauli rotatedLowering
  constructor
  · have h := hlin 1 1
    rw [one_smul, one_smul, one_smul, one_smul, ← hp] at h
    rw [h, offDiag_add, offDiag_conjTranspose]
  · rw [hq, hlin, offDiag_add, offDiag_smul, offDiag_smul, offDiag_conjTranspose]
    module

/-- The off-diagonal parts of the Pauli matrices in the computational basis. -/
theorem offDiag_pauli_one (b : B) (κ : Fin 3) : offDiag (rotatedPauli (1 : Op B) b κ)
    = onSite b (offDiag (pauli κ)) := by
  unfold rotatedPauli rotated
  rw [conjTranspose_one, one_mul, mul_one]
  ext s t
  rw [offDiag_apply]
  rw [onSite_apply, onSite_apply]
  by_cases h : s = t
  · subst h
    simp [offDiag_apply]
  · rw [ite_eq_right h]
    by_cases h1 : ∀ k, k ≠ b → s k = t k
    · rw [ite_eq_left h1, ite_eq_left h1, offDiag_apply, ite_eq_right]
      intro h2
      refine h (funext fun k => ?_)
      by_cases hk : k = b
      · rw [hk, h2]
      · exact h1 k hk
    · rw [ite_eq_right h1, ite_eq_right h1]

/-- One bond with the computational basis on `B` couples a lowering operator on `A` to a raising
operator on `B`. -/
theorem flipPart_lowering (UA : Op A) (a : A) (b : B) (J : ℝ) :
    flipPart (singleBond a b J) UA (1 : Op B) = ((J / 2 : ℝ) : ℂ) •
      (rotatedLowering UA a ⊗ₖ onSite b loweringᴴ
        + (rotatedLowering UA a)ᴴ ⊗ₖ onSite b lowering) := by
  obtain ⟨h0, h1⟩ := offDiag_pauli_lowering UA a
  have e0 : onSite b (offDiag (pauli 0)) = onSite b loweringᴴ + onSite b lowering := by
    have h : offDiag (pauli 0) = loweringᴴ + lowering := by
      ext x y
      fin_cases x <;> fin_cases y <;> simp [offDiag, pauli, lowering]
    rw [h]
    exact map_add (onSiteLin b) _ _
  have e1 : onSite b (offDiag (pauli 1))
      = (-Complex.I) • onSite b loweringᴴ + Complex.I • onSite b lowering := by
    have h : offDiag (pauli 1) = (-Complex.I) • loweringᴴ + Complex.I • lowering := by
      ext x y
      fin_cases x <;> fin_cases y <;> simp [offDiag, pauli, lowering]
    rw [h]
    change onSiteLin b _ = _
    rw [map_add, map_smul, map_smul]
    rfl
  have e2 : onSite b (offDiag (pauli 2)) = 0 := by
    have h : offDiag (pauli 2) = 0 := by
      ext x y
      fin_cases x <;> fin_cases y <;> simp [offDiag, pauli]
    rw [h]
    exact map_zero (onSiteLin b)
  rw [flipPart_single, Fin.sum_univ_three]
  simp only [offDiag_pauli_one, h0, h1, e0, e1, e2, kronecker_zero, smul_zero, add_zero]
  generalize rotatedLowering UA a = N
  simp only [sub_eq_add_neg, ← neg_smul, add_kronecker, kronecker_add, smul_kronecker,
    kronecker_smul, smul_smul, smul_add, mul_neg, neg_mul, neg_neg, Complex.I_mul_I]
  push_cast
  module

end Bond

section Square

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- If a cubic polynomial with constant term zero vanishes on `Nᴴ N`, it vanishes on `N Nᴴ`. -/
theorem cubic_swap (N : Matrix m m ℂ) {α β : ℝ}
    (h : Nᴴ * N * (Nᴴ * N - (α : ℂ) • 1) * (Nᴴ * N - (β : ℂ) • 1) = 0) :
    N * Nᴴ * (N * Nᴴ - (α : ℂ) • 1) * (N * Nᴴ - (β : ℂ) • 1) = 0 := by
  set Y := Nᴴ * N with hY
  have hYh : Yᴴ = Y := by rw [hY, conjTranspose_mul, conjTranspose_conjTranspose]
  let G := (Y - (α : ℂ) • 1) * (Y - (β : ℂ) • 1)
  have h1 : (N * G)ᴴ * (N * G) = 0 := by
    calc (N * G)ᴴ * (N * G) = Gᴴ * (Y * G) := by
          rw [conjTranspose_mul, hY]
          simp only [mul_assoc]
      _ = 0 := by
          have h2 : Y * G = 0 := by
            simp only [G]
            rw [← mul_assoc]
            exact h
          rw [h2, mul_zero]
  have h3 : N * G = 0 := conjTranspose_mul_self_eq_zero.1 h1
  have h4 : ∀ γ : ℂ, (N * Nᴴ - γ • 1) * N = N * (Y - γ • 1) := by
    intro γ
    rw [sub_mul, mul_sub, hY, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, mul_assoc]
  have h5 : ∀ γ : ℂ, Nᴴ * (N * Nᴴ - γ • 1) = (Y - γ • 1) * Nᴴ := by
    intro γ
    rw [sub_mul, mul_sub, hY, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, mul_assoc]
  calc N * Nᴴ * (N * Nᴴ - (α : ℂ) • 1) * (N * Nᴴ - (β : ℂ) • 1)
      = N * (Nᴴ * (N * Nᴴ - (α : ℂ) • 1)) * (N * Nᴴ - (β : ℂ) • 1) := by simp only [mul_assoc]
    _ = N * (Y - (α : ℂ) • 1) * (Nᴴ * (N * Nᴴ - (β : ℂ) • 1)) := by
        rw [h5]
        simp only [mul_assoc]
    _ = N * G * Nᴴ := by
        rw [h5]
        simp only [G, mul_assoc]
    _ = 0 := by rw [h3, zero_mul]

/-- The algebra of `c (N ⊗ P + Nᴴ ⊗ Pᴴ)` for a partial isometry `P` with `P² = 0` and
`P Pᴴ + Pᴴ P = 1`. -/
theorem ladder_square (N : Matrix m m ℂ) (P : Matrix n n ℂ) (c : ℝ) (h0 : P * P = 0)
    (h1 : P * Pᴴ + Pᴴ * P = 1) (h2 : P * Pᴴ * P = P) :
    let X := (c : ℂ) • (N ⊗ₖ P + Nᴴ ⊗ₖ Pᴴ)
    X * X = ((c ^ 2 : ℝ) : ℂ) • ((N * Nᴴ) ⊗ₖ (P * Pᴴ) + (Nᴴ * N) ⊗ₖ (Pᴴ * P)) ∧
    X * X * X = ((c ^ 3 : ℝ) : ℂ) • ((N * Nᴴ * N) ⊗ₖ P + (Nᴴ * N * Nᴴ) ⊗ₖ Pᴴ) ∧
    X * X * (X * X) = ((c ^ 4 : ℝ) : ℂ) • ((N * Nᴴ * (N * Nᴴ)) ⊗ₖ (P * Pᴴ)
      + (Nᴴ * N * (Nᴴ * N)) ⊗ₖ (Pᴴ * P)) ∧
    ∀ α β : ℝ, Nᴴ * N * (Nᴴ * N - (α : ℂ) • 1) * (Nᴴ * N - (β : ℂ) • 1) = 0 →
      X * X * (X * X - ((c ^ 2 * α : ℝ) : ℂ) • 1) * (X * X - ((c ^ 2 * β : ℝ) : ℂ) • 1) = 0 := by
  intro X
  have h0' : Pᴴ * Pᴴ = 0 := by rw [← conjTranspose_mul, h0, conjTranspose_zero]
  have h2' : Pᴴ * P * Pᴴ = Pᴴ := by
    have h := congrArg conjTranspose h2
    rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, ← mul_assoc] at h
  have e1 : P * Pᴴ * (P * Pᴴ) = P * Pᴴ := by rw [← mul_assoc, h2]
  have e2 : Pᴴ * P * (Pᴴ * P) = Pᴴ * P := by rw [← mul_assoc, h2']
  have e3 : P * Pᴴ * (Pᴴ * P) = 0 := by
    calc P * Pᴴ * (Pᴴ * P) = P * (Pᴴ * Pᴴ) * P := by simp only [mul_assoc]
      _ = 0 := by rw [h0', mul_zero, zero_mul]
  have e4 : Pᴴ * P * (P * Pᴴ) = 0 := by
    calc Pᴴ * P * (P * Pᴴ) = Pᴴ * (P * P) * Pᴴ := by simp only [mul_assoc]
      _ = 0 := by rw [h0, mul_zero, zero_mul]
  have e5 : P * Pᴴ * Pᴴ = 0 := by rw [mul_assoc, h0', mul_zero]
  have e6 : Pᴴ * P * P = 0 := by rw [mul_assoc, h0, mul_zero]
  have k2 : X * X = ((c ^ 2 : ℝ) : ℂ) • ((N * Nᴴ) ⊗ₖ (P * Pᴴ) + (Nᴴ * N) ⊗ₖ (Pᴴ * P)) := by
    simp only [X]
    rw [smul_mul_smul_comm]
    simp only [add_mul, mul_add, ← mul_kronecker_mul, h0, h0', kronecker_zero, zero_add, add_zero]
    congr 1
    · push_cast
      ring
    · rw [add_comm]
  have mk : ∀ R S R' S' : Matrix m m ℂ,
      (R ⊗ₖ (P * Pᴴ) + S ⊗ₖ (Pᴴ * P)) * (R' ⊗ₖ (P * Pᴴ) + S' ⊗ₖ (Pᴴ * P))
        = (R * R') ⊗ₖ (P * Pᴴ) + (S * S') ⊗ₖ (Pᴴ * P) := by
    intro R S R' S'
    simp only [add_mul, mul_add, ← mul_kronecker_mul, e1, e2, e3, e4, kronecker_zero, add_zero,
      zero_add]
  refine ⟨k2, ?_, ?_, fun α β h => ?_⟩
  · rw [k2]
    simp only [X]
    rw [smul_mul_smul_comm]
    simp only [add_mul, mul_add, ← mul_kronecker_mul, h2, h2', e5, e6, kronecker_zero, add_zero,
      zero_add]
    congr 1
    push_cast
    ring
  · rw [k2, smul_mul_smul_comm, mk]
    congr 1
    push_cast
    ring
  · have ks : ∀ γ : ℝ, X * X - ((c ^ 2 * γ : ℝ) : ℂ) • 1 = ((c ^ 2 : ℝ) : ℂ) •
        ((N * Nᴴ - (γ : ℂ) • 1) ⊗ₖ (P * Pᴴ) + (Nᴴ * N - (γ : ℂ) • 1) ⊗ₖ (Pᴴ * P)) := by
      intro γ
      have h3 : (1 : Matrix (m × n) (m × n) ℂ)
          = (1 : Matrix m m ℂ) ⊗ₖ (P * Pᴴ) + (1 : Matrix m m ℂ) ⊗ₖ (Pᴴ * P) := by
        rw [← kronecker_add, h1, one_kronecker_one]
      rw [k2, h3]
      simp only [sub_eq_add_neg, ← neg_smul, add_kronecker, smul_kronecker]
      push_cast
      module
    rw [ks, ks, k2, smul_mul_smul_comm, mk, smul_mul_smul_comm, mk, h, cubic_swap N h]
    simp

end Square

end SignFloor
