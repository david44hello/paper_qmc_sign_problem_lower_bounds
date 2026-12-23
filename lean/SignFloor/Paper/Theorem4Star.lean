/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SignFloor.Fock.Chain

/-!
# The exchange cycle on a star with four vertices

Two particles with equal spin on a star with center `0` and leaves `1, 2, 3` can be exchanged by six
hops. The product of the six matrix elements has the sign of the exchange.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace SignFloor

section Integers

/-- The matrix `σᶻ` with integer entries. -/
def signInt : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, -1]

/-- The lowering matrix with integer entries. -/
def lowerInt : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 0, 0]

/-- The raising matrix with integer entries. -/
def raiseInt : Matrix (Fin 2) (Fin 2) ℤ := !![0, 0; 1, 0]

/-- The integer matrix elements of a hop from mode `q` to mode `p`. -/
def hopInt {ι : Type*} [Fintype ι] [LinearOrder ι] (p q : ι) (s t : Config ι) : ℤ :=
  ∏ j, ((if j < p then signInt else if j = p then raiseInt else 1)
    * (if j < q then signInt else if j = q then lowerInt else 1)) (s j) (t j)

theorem hop_eq_hopInt {ι : Type*} [Fintype ι] [LinearOrder ι] (p q : ι) (s t : Config ι) :
    (create p * annihilate q) s t = (hopInt p q s t : ℂ) := by
  have h1 : pauli 2 = signInt.map (Int.cast : ℤ → ℂ) := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [pauli, signInt]
  have h2 : lower = lowerInt.map (Int.cast : ℤ → ℂ) := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [lower, lowerInt]
  have h3 : lowerᴴ = raiseInt.map (Int.cast : ℤ → ℂ) := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [lower, raiseInt]
  have h4 : (1 : Matrix (Fin 2) (Fin 2) ℂ) = (1 : Matrix (Fin 2) (Fin 2) ℤ).map Int.cast := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  rw [create_eq]
  unfold annihilate hopInt
  rw [tensor_mul]
  unfold tensor
  rw [Int.cast_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  have h5 : (if j < p then pauli 2 else if j = p then lowerᴴ else 1)
      = (if j < p then signInt else if j = p then raiseInt else 1).map (Int.cast : ℤ → ℂ) := by
    split_ifs
    exacts [h1, h3, h4]
  have h6 : (if j < q then pauli 2 else if j = q then lower else 1)
      = (if j < q then signInt else if j = q then lowerInt else 1).map (Int.cast : ℤ → ℂ) := by
    split_ifs
    exacts [h1, h2, h4]
  beta_reduce
  rw [h5, h6, Matrix.mul_apply, Matrix.mul_apply, Int.cast_sum]
  simp only [map_apply, Int.cast_mul]

end Integers

section Star

/-- The occupation with two particles with spin up, at the sites `i` and `j` of four sites. -/
def pairAt (i j : Fin 4) : Config (Mode 4) := fun p =>
  Sum.elim (fun k => if k = i ∨ k = j then 1 else 0) (fun _ => 0) (modeEquiv p)

/-- The six occupations of the exchange cycle. -/
def exchangeCycle : Fin 6 → Config (Mode 4) :=
  ![pairAt 1 2, pairAt 0 2, pairAt 3 2, pairAt 3 0, pairAt 3 1, pairAt 0 1]

theorem hubbard_apply_ne {M : ℕ} (T : Matrix (Fin M) (Fin M) ℂ) (U : ℝ) {s t : Config (Mode M)}
    (h : s ≠ t) : hubbard T U s t
      = ∑ i, ∑ j, T i j * ((hopInt (up i) (up j) s t + hopInt (down i) (down j) s t : ℤ) : ℂ) := by
  have h1 : ((U : ℂ) • ∑ i, number (up i) * number (down i) : Op (Mode M)) s t = 0 := by
    rw [Matrix.smul_apply, Matrix.sum_apply, Finset.sum_eq_zero, smul_zero]
    intro i _
    rw [number_eq, number_eq, diagonal_mul_diagonal, diagonal_apply_ne _ h]
  unfold hubbard hopping
  rw [Matrix.add_apply, h1, add_zero]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, hop_eq_hopInt, smul_eq_mul,
    Int.cast_add]

/-- If exactly one hop joins two occupations, then the matrix element is this hopping amplitude
times the sign of the hop. -/
theorem hubbard_single_hop (T : Matrix (Fin 4) (Fin 4) ℂ) (U : ℝ) {s t : Config (Mode 4)}
    (h : s ≠ t) (i j : Fin 4) (e : ℤ)
    (h1 : ∀ p q, hopInt (up p) (up q) s t + hopInt (down p) (down q) s t
      = if p = i ∧ q = j then e else 0) : hubbard T U s t = T i j * e := by
  rw [hubbard_apply_ne T U h, Finset.sum_eq_single i, Finset.sum_eq_single j]
  · rw [h1, ite_eq_left ⟨rfl, rfl⟩]
  · intro q _ hq
    rw [h1, ite_eq_right fun h2 => hq h2.2, Int.cast_zero, mul_zero]
  · simp
  · intro p _ hp
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [h1, ite_eq_right fun h2 => hp h2.1, Int.cast_zero, mul_zero]
  · simp

theorem exchangeCycle_injective : Function.Injective exchangeCycle := by
  decide +kernel

theorem exchangeCycle_sector (k : Fin 6) : InSector 2 0 (exchangeCycle k) := by
  revert k
  decide +kernel

theorem exchangeCycle_product {T : Matrix (Fin 4) (Fin 4) ℂ} (hT : T.IsHermitian) (U : ℝ) :
    ∏ k, hubbard T U (exchangeCycle (k + 1)) (exchangeCycle k)
      = -((‖T 0 1‖ * ‖T 0 2‖ * ‖T 0 3‖ : ℝ) : ℂ) ^ 2 := by
  have h0 : hubbard T U (exchangeCycle 1) (exchangeCycle 0) = T 0 1 * (1 : ℤ) :=
    hubbard_single_hop T U (by decide +kernel) 0 1 1 (by decide +kernel)
  have h1 : hubbard T U (exchangeCycle 2) (exchangeCycle 1) = T 3 0 * (-1 : ℤ) :=
    hubbard_single_hop T U (by decide +kernel) 3 0 (-1) (by decide +kernel)
  have h2 : hubbard T U (exchangeCycle 3) (exchangeCycle 2) = T 0 2 * (1 : ℤ) :=
    hubbard_single_hop T U (by decide +kernel) 0 2 1 (by decide +kernel)
  have h3 : hubbard T U (exchangeCycle 4) (exchangeCycle 3) = T 1 0 * (1 : ℤ) :=
    hubbard_single_hop T U (by decide +kernel) 1 0 1 (by decide +kernel)
  have h4 : hubbard T U (exchangeCycle 5) (exchangeCycle 4) = T 0 3 * (-1 : ℤ) :=
    hubbard_single_hop T U (by decide +kernel) 0 3 (-1) (by decide +kernel)
  have h5 : hubbard T U (exchangeCycle 0) (exchangeCycle 5) = T 2 0 * (-1 : ℤ) :=
    hubbard_single_hop T U (by decide +kernel) 2 0 (-1) (by decide +kernel)
  have e : ∀ k : Fin 4, T 0 k * T k 0 = (‖T 0 k‖ : ℂ) ^ 2 := fun k => by
    rw [← hT.apply k 0, Complex.star_def, Complex.mul_conj']
  have h6 : ∏ k, hubbard T U (exchangeCycle (k + 1)) (exchangeCycle k)
      = hubbard T U (exchangeCycle 1) (exchangeCycle 0)
        * hubbard T U (exchangeCycle 2) (exchangeCycle 1)
        * hubbard T U (exchangeCycle 3) (exchangeCycle 2)
        * hubbard T U (exchangeCycle 4) (exchangeCycle 3)
        * hubbard T U (exchangeCycle 5) (exchangeCycle 4)
        * hubbard T U (exchangeCycle 0) (exchangeCycle 5) := Fin.prod_univ_six _
  rw [h6, h0, h1, h2, h3, h4, h5]
  push_cast
  linear_combination (-(T 0 2 * T 2 0) * (T 0 3 * T 3 0)) * e 1
    - (‖T 0 1‖ : ℂ) ^ 2 * (T 0 3 * T 3 0) * e 2 - (‖T 0 1‖ : ℂ) ^ 2 * (‖T 0 2‖ : ℂ) ^ 2 * e 3

/-- **Theorem 4 (iii), the contrast.** Two particles with equal spin on four sites, where the center
`0` is joined to the leaves `1, 2, 3`, pass through a cycle of six different occupations. The
product of the six matrix elements is `-|t₀₁ t₀₂ t₀₃|²`, while six nonpositive entries have a
nonnegative product. So if the three hops are present, no change of the phases of the occupation
states makes the Hamiltonian stoquastic. Hops between leaves and energies of the sites play no
role. -/
theorem theorem_4_iii_star {T : Matrix (Fin 4) (Fin 4) ℂ} (hT : T.IsHermitian) (U : ℝ) :
    (∃ s : Fin 6 → Config (Mode 4), Function.Injective s ∧ (∀ k, InSector 2 0 (s k))
      ∧ ∏ k, hubbard T U (s (k + 1)) (s k) = -((‖T 0 1‖ * ‖T 0 2‖ * ‖T 0 3‖ : ℝ) : ℂ) ^ 2)
      ∧ (T 0 1 ≠ 0 → T 0 2 ≠ 0 → T 0 3 ≠ 0 → ∀ D : Config (Mode 4) → ℂ, (∀ s, ‖D s‖ = 1) →
        ∃ s t, InSector 2 0 s ∧ InSector 2 0 t ∧ s ≠ t
          ∧ ¬ rotated (diagonal D) (hubbard T U) s t ≤ 0) := by
  refine ⟨⟨exchangeCycle, exchangeCycle_injective, exchangeCycle_sector,
    exchangeCycle_product hT U⟩, fun h1 h2 h3 D hD => ?_⟩
  by_contra hcon
  push Not at hcon
  have h4 : ∀ k : Fin 6, rotated (diagonal D) (hubbard T U) (exchangeCycle (k + 1))
      (exchangeCycle k) ≤ 0 := fun k =>
    hcon _ _ (exchangeCycle_sector _) (exchangeCycle_sector _)
      (exchangeCycle_injective.ne (by revert k; decide))
  have h5 : ∀ s t, rotated (diagonal D) (hubbard T U) s t
      = star (D s) * hubbard T U s t * D t := fun s t => by
    unfold rotated
    rw [diagonal_conjTranspose, mul_diagonal, diagonal_mul, Pi.star_apply]
  have h6 : 0 ≤ ∏ k : Fin 6, -(rotated (diagonal D) (hubbard T U) (exchangeCycle (k + 1))
      (exchangeCycle k)) := Finset.prod_nonneg fun k _ => neg_nonneg.2 (h4 k)
  have h7 : ∀ s, star (D s) * D s = 1 := fun s => by
    rw [Complex.star_def, Complex.conj_mul', hD]
    simp
  have h8 : ∏ k : Fin 6, -(rotated (diagonal D) (hubbard T U) (exchangeCycle (k + 1))
      (exchangeCycle k)) = ∏ k, hubbard T U (exchangeCycle (k + 1)) (exchangeCycle k) := by
    have h9 : ∏ k : Fin 6, star (D (exchangeCycle (k + 1))) = ∏ k : Fin 6, star
        (D (exchangeCycle k)) :=
      Equiv.prod_comp (Equiv.addRight (1 : Fin 6)) fun k => star (D (exchangeCycle k))
    have h10 : (∏ k : Fin 6, star (D (exchangeCycle k))) * ∏ k, D (exchangeCycle k) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun k _ => h7 _
    simp only [h5]
    rw [Finset.prod_neg, Finset.prod_mul_distrib, Finset.prod_mul_distrib, h9, Finset.card_univ,
      Fintype.card_fin]
    linear_combination (∏ k, hubbard T U (exchangeCycle (k + 1)) (exchangeCycle k)) * h10
  rw [h8, exchangeCycle_product hT U, neg_nonneg, ← Complex.ofReal_pow] at h6
  have h9 : (‖T 0 1‖ * ‖T 0 2‖ * ‖T 0 3‖) ^ 2 ≤ 0 := by exact_mod_cast h6
  have h10 : 0 < ‖T 0 1‖ * ‖T 0 2‖ * ‖T 0 3‖ := by positivity
  nlinarith

end Star

end SignFloor
