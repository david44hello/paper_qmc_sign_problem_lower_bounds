/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SignFloor.Cluster.Values

/-!
# The spectrum of one bond in the singlet and Fourier basis
-/

@[expose] public section

open Matrix
open scoped Kronecker

namespace SignFloor

section PairOperators

theorem pairOp_mul (M N : Matrix (Fin 4) (Fin 4) ℂ) : pairOp M * pairOp N = pairOp (M * N) := by
  have h : ∀ X, pairOp X = X.submatrix pairEquiv pairEquiv := fun _ => rfl
  rw [h, h, h, submatrix_mul_equiv]

theorem pairOp_conjTranspose (M : Matrix (Fin 4) (Fin 4) ℂ) : (pairOp M)ᴴ = pairOp Mᴴ := rfl

theorem pairOp_one : pairOp 1 = 1 := by
  have h : ∀ X, pairOp X = X.submatrix pairEquiv pairEquiv := fun _ => rfl
  rw [h, submatrix_one_equiv]

theorem trace_pairOp (M : Matrix (Fin 4) (Fin 4) ℂ) : trace (pairOp M) = trace M := by
  unfold trace
  exact Equiv.sum_comp pairEquiv fun i => M i i

theorem offDiag_pairOp (M : Matrix (Fin 4) (Fin 4) ℂ) :
    offDiag (pairOp M) = pairOp (offDiag M) := by
  ext s t
  unfold offDiag pairOp
  have h : s = t ↔ pairIndex s = pairIndex t := (pairEquiv.injective.eq_iff (a := s) (b := t)).symm
  simp only [h]

theorem eq_pairOp {X : Op (Fin 2)} {M : Matrix (Fin 4) (Fin 4) ℂ}
    (h : ∀ i j, X (ofPairIndex i) (ofPairIndex j) = M i j) : X = pairOp M := by
  ext s t
  have hs : ofPairIndex (pairIndex s) = s := pairEquiv.left_inv s
  have ht : ofPairIndex (pairIndex t) = t := pairEquiv.left_inv t
  rw [← hs, ← ht, h]
  unfold pairOp
  rw [hs, ht]

/-- The matrix `x ⊗ 1` or `1 ⊗ x` in the basis `|00⟩, |01⟩, |10⟩, |11⟩`. -/
def siteFour (a : Fin 2) (x : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  if a = 0 then !![x 0 0, 0, x 0 1, 0; 0, x 0 0, 0, x 0 1; x 1 0, 0, x 1 1, 0; 0, x 1 0, 0, x 1 1]
  else !![x 0 0, x 0 1, 0, 0; x 1 0, x 1 1, 0, 0; 0, 0, x 0 0, x 0 1; 0, 0, x 1 0, x 1 1]

theorem onSite_eq_pairOp (a : Fin 2) (x : Matrix (Fin 2) (Fin 2) ℂ) :
    onSite a x = pairOp (siteFour a x) := by
  refine eq_pairOp fun i j => ?_
  fin_cases a
  · fin_cases i <;> fin_cases j <;> simp [ofPairIndex, onSite_zero_apply, siteFour]
  · fin_cases i <;> fin_cases j <;> simp [ofPairIndex, onSite_one_apply, siteFour]

theorem rotated_pairOp (M X : Matrix (Fin 4) (Fin 4) ℂ) :
    rotated (pairOp M) (pairOp X) = pairOp (Mᴴ * X * M) := by
  unfold rotated
  rw [pairOp_conjTranspose, pairOp_mul, pairOp_mul]

end PairOperators

section Lowering

/-- The matrix `|1⟩⟨0|`. -/
def lowering : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

/-- The off-diagonal part of `|1⟩⟨0|` at the site `a` in the Fourier basis. -/
noncomputable def dftLowering (a : Fin 2) : Matrix (Fin 4) (Fin 4) ℂ :=
  let c := ((1 / √3 : ℝ) : ℂ)
  let d := ((1 / √2 : ℝ) : ℂ)
  let e : ℂ := if a = 0 then 1 else -1
  !![0, -(e * c * d), -(e * c * d), -(e * c * d);
     e * c * d, 0, -(d * omega ^ 2 / 3), -(d * omega / 3);
     e * c * d * omega, -(d / 3), 0, -(d * omega / 3);
     e * c * d * omega ^ 2, -(d / 3), -(d * omega ^ 2 / 3), 0]

theorem offDiag_dft_lowering (a : Fin 2) :
    offDiag (dftMatrixᴴ * siteFour a lowering * dftMatrix) = dftLowering a := by
  have hw := omega_sum
  have hj := omega_conj
  have hc := inv_sqrt_three_sq
  have hd := inv_sqrt_two_sq
  rw [dftMatrix_eq]
  unfold dftLowering
  have cc : (starRingEnd ℂ) ((1 / √3 : ℝ) : ℂ) = ((1 / √3 : ℝ) : ℂ) := Complex.conj_ofReal _
  have cd : (starRingEnd ℂ) ((1 / √2 : ℝ) : ℂ) = ((1 / √2 : ℝ) : ℂ) := Complex.conj_ofReal _
  generalize ((1 / √3 : ℝ) : ℂ) = c at *
  generalize ((1 / √2 : ℝ) : ℂ) = d at *
  generalize omega = w at *
  ext i j
  unfold offDiag
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  simp only [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply, RCLike.star_def]
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [siteFour, lowering, cc, cd, hj] <;> grind

/-- The matrix `Nᴴ N` for the off-diagonal part `N` of a lowering operator. -/
noncomputable def dftSquare (a : Fin 2) : Matrix (Fin 4) (Fin 4) ℂ :=
  let c := ((1 / √3 : ℝ) : ℂ)
  let e : ℂ := if a = 0 then 1 else -1
  let w := omega
  !![1 / 2, e * c / 6, e * c / 6 * w, e * c / 6 * w ^ 2;
     e * c / 6, 5 / 18, 1 / 6 + w ^ 2 / 18, 1 / 6 + w / 18;
     e * c / 6 * w ^ 2, 1 / 6 + w / 18, 5 / 18, 1 / 6 + w ^ 2 / 18;
     e * c / 6 * w, 1 / 6 + w ^ 2 / 18, 1 / 6 + w / 18, 5 / 18]

/-- The projection onto the triplet vector `(1, ω, ω²) / √3`. -/
noncomputable def dftProjection : Matrix (Fin 4) (Fin 4) ℂ :=
  let w := omega
  !![0, 0, 0, 0;
     0, 1 / 3, w ^ 2 / 3, w / 3;
     0, w / 3, 1 / 3, w ^ 2 / 3;
     0, w ^ 2 / 3, w / 3, 1 / 3]

theorem dftLowering_sq (a : Fin 2) : (dftLowering a)ᴴ * dftLowering a = dftSquare a := by
  have hw := omega_sum
  have hj := omega_conj
  have hc := inv_sqrt_three_sq
  have hd := inv_sqrt_two_sq
  unfold dftLowering dftSquare
  have cc : (starRingEnd ℂ) ((1 / √3 : ℝ) : ℂ) = ((1 / √3 : ℝ) : ℂ) := Complex.conj_ofReal _
  have cd : (starRingEnd ℂ) ((1 / √2 : ℝ) : ℂ) = ((1 / √2 : ℝ) : ℂ) := Complex.conj_ofReal _
  generalize ((1 / √3 : ℝ) : ℂ) = c at *
  generalize ((1 / √2 : ℝ) : ℂ) = d at *
  generalize omega = w at *
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  have c3 : (starRingEnd ℂ) 3 = 3 := map_ofNat _ 3
  simp only [conjTranspose_apply, RCLike.star_def]
  fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [cc, cd, hj, c3] <;> grind

theorem dftSquare_sq (a : Fin 2) : dftSquare a * dftSquare a
    = (5 / 9 : ℂ) • dftSquare a - (2 / 27 : ℂ) • dftProjection := by
  have hw := omega_sum
  have hc := inv_sqrt_three_sq
  unfold dftSquare dftProjection
  generalize ((1 / √3 : ℝ) : ℂ) = c at *
  generalize omega = w at *
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases a <;> fin_cases i <;> fin_cases j <;> simp <;> grind

theorem dftProjection_mul (a : Fin 2) :
    dftProjection * dftSquare a = (2 / 9 : ℂ) • dftProjection := by
  have hw := omega_sum
  unfold dftSquare dftProjection
  generalize ((1 / √3 : ℝ) : ℂ) = c at *
  generalize omega = w at *
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases a <;> fin_cases i <;> fin_cases j <;> simp <;> grind

theorem trace_dftSquare (a : Fin 2) : trace (dftSquare a) = 4 / 3 := by
  simp [trace, Fin.sum_univ_four, dftSquare]
  norm_num

theorem trace_dftProjection : trace dftProjection = 1 := by
  simp [trace, Fin.sum_univ_four, dftProjection]
  norm_num

end Lowering

end SignFloor
