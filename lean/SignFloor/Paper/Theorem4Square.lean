/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SignFloor.Fock.Chain

/-!
# Theorem 4 (iv): orbitals with participation ratio one half on the square

On the cycle with four sites the bonding and antibonding orbitals of the two diagonals have inverse
participation ratio `1 / 2`, and the Hubbard Hamiltonian is stoquastic in them for every `U ≥ 0`.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace SignFloor

section Integers

/-- The adjacency matrix of the cycle `0, 1, 2, 3` with integer entries. -/
def squareInt : Matrix (Fin 4) (Fin 4) ℤ := !![0, 1, 0, 1; 1, 0, 1, 0; 0, 1, 0, 1; 1, 0, 1, 0]

/-- The orbitals for spin up times `√2`, with integer entries. -/
def squareUpInt : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 1, 0, 0; 0, 0, 1, 1; -1, 1, 0, 0; 0, 0, 1, -1]

/-- The orbitals for spin down times `√2`, with integer entries. -/
def squareDownInt : Matrix (Fin 4) (Fin 4) ℤ :=
  !![-1, 1, 0, 0; 0, 0, 1, -1; 1, 1, 0, 0; 0, 0, 1, 1]

/-- Four times the interaction tensor at `U = 1`, with integer entries. -/
def squareTensorInt (p q r s : Fin 4) : ℤ :=
  ∑ i, squareUpInt i p * squareUpInt i q * (squareDownInt i r * squareDownInt i s)

theorem squareHopping_apply (t : ℝ) (i j : Fin 4) :
    squareHopping t i j = -(t : ℂ) * (squareInt i j : ℂ) := by
  fin_cases i <;> fin_cases j <;> simp [squareHopping, squareInt]

theorem squareUp_apply (i p : Fin 4) :
    squareUp i p = ((√2)⁻¹ : ℂ) * (squareUpInt i p : ℂ) := by
  fin_cases i <;> fin_cases p <;> simp [squareUp, squareUpInt]

theorem squareDown_apply (i p : Fin 4) :
    squareDown i p = ((√2)⁻¹ : ℂ) * (squareDownInt i p : ℂ) := by
  fin_cases i <;> fin_cases p <;> simp [squareDown, squareDownInt]

end Integers

section Half

variable {u : Matrix (Fin 4) (Fin 4) ℂ} {A : Matrix (Fin 4) (Fin 4) ℤ}

theorem inv_sqrt_two_mul_self : ((√2)⁻¹ : ℂ) * ((√2)⁻¹ : ℂ) = 1 / 2 := by
  have h : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [← mul_inv, h]
  norm_num

theorem star_mul_half (hu : ∀ i p, u i p = ((√2)⁻¹ : ℂ) * (A i p : ℂ)) (i j p q : Fin 4) :
    star (u i p) * u j q = 1 / 2 * ((A i p * A j q : ℤ) : ℂ) := by
  have h : star (u i p) = ((√2)⁻¹ : ℂ) * (A i p : ℂ) := by
    rw [hu, Complex.star_def, map_mul, map_inv₀, Complex.conj_ofReal, map_intCast]
  rw [h, hu]
  push_cast
  linear_combination ((A i p : ℂ) * (A j q : ℂ)) * inv_sqrt_two_mul_self

theorem half_unitary (hu : ∀ i p, u i p = ((√2)⁻¹ : ℂ) * (A i p : ℂ))
    (hA : ∀ i j, ∑ k, A i k * A j k = if i = j then 2 else 0) : u ∈ unitaryGroup (Fin 4) ℂ := by
  rw [mem_unitaryGroup_iff]
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have h : ∀ k, u i k * (star u) k j = 1 / 2 * ((A i k * A j k : ℤ) : ℂ) := fun k => by
    rw [Matrix.star_apply, mul_comm, star_mul_half hu, mul_comm (A j k)]
  simp only [h]
  rw [← Finset.mul_sum, ← Int.cast_sum, hA]
  split_ifs <;> norm_num

theorem half_participation (hu : ∀ i p, u i p = ((√2)⁻¹ : ℂ) * (A i p : ℂ))
    (hA : ∑ i, ∑ p, A i p ^ 4 = 8) : participation u = 1 / 2 := by
  have h2 : (√2 : ℝ) ^ 4 = 4 := by
    have h3 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    calc (√2 : ℝ) ^ 4 = (√2 ^ 2) ^ 2 := by ring
      _ = 4 := by rw [h3]; norm_num
  have h : ∀ i p, ‖u i p‖ ^ 4 = 1 / 4 * ((A i p ^ 4 : ℤ) : ℝ) := fun i p => by
    rw [hu, norm_mul, norm_inv, Complex.norm_real, Complex.norm_intCast,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2), mul_pow, inv_pow, h2,
      (by decide : Even 4).pow_abs]
    push_cast
    ring
  unfold participation
  simp only [h, ← Finset.mul_sum, ← Int.cast_sum]
  rw [hA]
  norm_num

/-- In both families of orbitals the hopping joins only the orbitals `1` and `2`. -/
theorem half_hopping (hu : ∀ i p, u i p = ((√2)⁻¹ : ℂ) * (A i p : ℂ))
    (hA : ∀ p q, ∑ j, ∑ i, squareInt i j * (A i p * A j q)
      = if p = 1 ∧ q = 2 ∨ p = 2 ∧ q = 1 then 4 else 0) (t : ℝ) (p q : Fin 4) :
    (uᴴ * squareHopping t * u) p q
      = if p = 1 ∧ q = 2 ∨ p = 2 ∧ q = 1 then ((-(2 * t) : ℝ) : ℂ) else 0 := by
  have h : (uᴴ * squareHopping t * u) p q
      = -(t : ℂ) / 2 * ((∑ j, ∑ i, squareInt i j * (A i p * A j q) : ℤ) : ℂ) := by
    rw [Matrix.mul_apply, Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul, Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [conjTranspose_apply, squareHopping_apply, Int.cast_mul]
    linear_combination (-(t : ℂ) * (squareInt i j : ℂ)) * star_mul_half hu i j p q
  rw [h, hA]
  split_ifs
  · push_cast
    ring
  · simp

end Half

section Square

theorem squareUp_mem : squareUp ∈ unitaryGroup (Fin 4) ℂ :=
  half_unitary squareUp_apply (by decide +kernel)

theorem squareDown_mem : squareDown ∈ unitaryGroup (Fin 4) ℂ :=
  half_unitary squareDown_apply (by decide +kernel)

theorem squareUp_hopping (t : ℝ) (p q : Fin 4) : (squareUpᴴ * squareHopping t * squareUp) p q
    = if p = 1 ∧ q = 2 ∨ p = 2 ∧ q = 1 then ((-(2 * t) : ℝ) : ℂ) else 0 :=
  half_hopping squareUp_apply (by decide +kernel) t p q

theorem squareDown_hopping (t : ℝ) (p q : Fin 4) :
    (squareDownᴴ * squareHopping t * squareDown) p q
      = if p = 1 ∧ q = 2 ∨ p = 2 ∧ q = 1 then ((-(2 * t) : ℝ) : ℂ) else 0 :=
  half_hopping squareDown_apply (by decide +kernel) t p q

theorem square_tensor (U : ℝ) (p q r s : Fin 4) :
    interactionTensor U squareUp squareDown p q r s
      = ((U / 4 * (squareTensorInt p q r s : ℝ) : ℝ) : ℂ) := by
  unfold interactionTensor squareTensorInt
  simp only [star_mul_half squareUp_apply, star_mul_half squareDown_apply]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- An entry of the tensor vanishes, or it is diagonal, or it is nonpositive and moves both spin
directions between neighbouring orbitals. -/
theorem squareTensorInt_cases (p q r s : Fin 4) : squareTensorInt p q r s = 0 ∨ (p = q ∧ r = s) ∨
    (squareTensorInt p q r s ≤ 0 ∧ ((q : ℕ) = p + 1 ∨ (p : ℕ) = q + 1)
      ∧ ((s : ℕ) = r + 1 ∨ (r : ℕ) = s + 1)) := by
  revert p q r s
  decide +kernel

theorem squareTensorInt_weight : ∑ p, ∑ q, ∑ r, ∑ s,
    (if (p, r) ≠ (q, s) then squareTensorInt p q r s ^ 2 else 0) = 32 := by
  decide +kernel

theorem square_offDiagonalWeight (U : ℝ) :
    offDiagonalWeight U squareUp squareDown = 2 * U ^ 2 := by
  have h : ∀ p q r s : Fin 4,
      (if (p, r) ≠ (q, s) then ‖interactionTensor U squareUp squareDown p q r s‖ ^ 2 else 0)
        = U ^ 2 / 16
          * ((if (p, r) ≠ (q, s) then squareTensorInt p q r s ^ 2 else 0 : ℤ) : ℝ) := by
    intro p q r s
    split_ifs
    · rw [square_tensor, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      push_cast
      ring
    · simp
  unfold offDiagonalWeight
  simp only [h, ← Finset.mul_sum, ← Int.cast_sum]
  rw [squareTensorInt_weight]
  push_cast
  ring

/-- For `t ≥ 0` and `U ≥ 0` all off-diagonal entries of the Hamiltonian are nonpositive. -/
theorem square_nonpos {t U : ℝ} (ht : 0 ≤ t) (hU : 0 ≤ U) {s s' : Config (Mode 4)} (hs : s ≠ s') :
    orbitalHubbard (squareHopping t) U squareUp squareDown s s' ≤ 0 := by
  have h1 : ∀ p q : Fin 4,
      (if p = 1 ∧ q = 2 ∨ p = 2 ∧ q = 1 then ((-(2 * t) : ℝ) : ℂ) else 0)
          * (create (up p) * annihilate (up q)) s s' ≤ 0
        ∧ (if p = 1 ∧ q = 2 ∨ p = 2 ∧ q = 1 then ((-(2 * t) : ℝ) : ℂ) else 0)
          * (create (down p) * annihilate (down q)) s s' ≤ 0 := by
    intro p q
    split_ifs with h
    · have h2 : (q : ℕ) = p + 1 ∨ (p : ℕ) = q + 1 := by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      have h3 : ((-(2 * t) : ℝ) : ℂ) ≤ 0 := by
        rw [← Complex.ofReal_zero, Complex.real_le_real]
        linarith
      obtain ⟨h4, h5⟩ := site_hop_nonneg h2 s s'
      exact ⟨mul_nonpos_of_nonpos_of_nonneg h3 h4, mul_nonpos_of_nonpos_of_nonneg h3 h5⟩
    · simp
  unfold orbitalHubbard
  rw [Matrix.add_apply]
  refine add_nonpos ?_ ?_
  · simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      squareUp_hopping, squareDown_hopping]
    exact Finset.sum_nonpos fun p _ => Finset.sum_nonpos fun q _ =>
      add_nonpos (h1 p q).1 (h1 p q).2
  · simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, square_tensor]
    refine Finset.sum_nonpos fun p _ => Finset.sum_nonpos fun q _ =>
      Finset.sum_nonpos fun r _ => Finset.sum_nonpos fun r' _ => ?_
    rcases squareTensorInt_cases p q r r' with h | ⟨rfl, rfl⟩ | ⟨h, h2, h3⟩
    · simp [h]
    · have h4 : create (up p) * annihilate (up p) * (create (down r) * annihilate (down r))
          = number (up p) * number (down r) := rfl
      rw [h4, number_eq, number_eq, diagonal_mul_diagonal, diagonal_apply_ne _ hs, mul_zero]
    · refine mul_nonpos_of_nonpos_of_nonneg ?_ ?_
      · rw [← Complex.ofReal_zero, Complex.real_le_real]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by exact_mod_cast h)
      · rw [Matrix.mul_apply]
        exact Finset.sum_nonneg fun m _ =>
          mul_nonneg (site_hop_nonneg h2 s m).1 (site_hop_nonneg h3 m s').2

/-- **Theorem 4 (iv), the example.** On the cycle with four sites and hopping `-t` there are
orbitals with inverse participation ratio `1 / 2` for both spin directions in which the Hubbard
Hamiltonian is stoquastic for all `t ≥ 0` and `U ≥ 0`. The sign cost of these orbitals is zero in
every sector with at most four particles of each spin direction and at every temperature `β > 0`,
although the off-diagonal weight `2 U²` of the interaction
is positive for `U > 0`. -/
theorem theorem_4_iv_square {t U : ℝ} (ht : 0 ≤ t) (hU : 0 ≤ U) :
    squareUp ∈ unitaryGroup (Fin 4) ℂ ∧ squareDown ∈ unitaryGroup (Fin 4) ℂ ∧
    participation squareUp = 1 / 2 ∧ participation squareDown = 1 / 2 ∧
    offDiagonalWeight U squareUp squareDown = 2 * U ^ 2 ∧
    (0 < U → 0 < offDiagonalWeight U squareUp squareDown) ∧
    (∀ s s', s ≠ s' → orbitalHubbard (squareHopping t) U squareUp squareDown s s' ≤ 0) ∧
    ∀ (a b : ℕ) (β : ℝ), a ≤ 4 → b ≤ 4 → 0 < β →
      orbitalCost (squareHopping t) U a b β squareUp squareDown = 0 := by
  refine ⟨squareUp_mem, squareDown_mem, half_participation squareUp_apply (by decide +kernel),
    half_participation squareDown_apply (by decide +kernel), square_offDiagonalWeight U,
    fun h => ?_, fun s s' hs => square_nonpos ht hU hs, fun a b β _ _ _ => ?_⟩
  · rw [square_offDiagonalWeight]
    positivity
  · have h : comparison (restrict (InSector a b)
        (orbitalHubbard (squareHopping t) U squareUp squareDown))
        = restrict (InSector a b) (orbitalHubbard (squareHopping t) U squareUp squareDown) :=
      comparison_eq_self fun s s' hs => square_nonpos ht hU fun h => hs (Subtype.ext h)
    unfold orbitalCost
    rw [h, freeEnergy_orbitalHubbard squareUp_mem squareDown_mem, sub_self]

end Square

end SignFloor
