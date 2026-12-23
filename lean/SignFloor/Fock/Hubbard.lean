/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SignFloor.Fock.Exponential

/-!
# The Hubbard Hamiltonian on the Fock space

The modes are the sites with spin up, followed by the sites with spin down.
-/

@[expose] public section

open Matrix NormedSpace
open scoped Nat

namespace SignFloor

variable {M : ℕ}

noncomputable section

/-- A mode is a site with spin up or a site with spin down. -/
def modeEquiv : Mode M ≃ Fin M ⊕ Fin M := ofLex

/-- The one-particle matrix that acts as `A` on spin up and as `B` on spin down. -/
def spinBlock (A B : Matrix (Fin M) (Fin M) ℂ) : Matrix (Mode M) (Mode M) ℂ :=
  fun p q => fromBlocks A 0 0 B (modeEquiv p) (modeEquiv q)

end

@[simp] theorem modeEquiv_up (i : Fin M) : modeEquiv (up i) = Sum.inl i := rfl

@[simp] theorem modeEquiv_down (i : Fin M) : modeEquiv (down i) = Sum.inr i := rfl

theorem up_ne_down (i j : Fin M) : up i ≠ down j := fun h => by
  have h1 := congrArg modeEquiv h
  simp at h1

theorem up_injective : Function.Injective (up : Fin M → Mode M) := fun i j h => by
  have h1 := congrArg modeEquiv h
  simpa using h1

theorem down_injective : Function.Injective (down : Fin M → Mode M) := fun i j h => by
  have h1 := congrArg modeEquiv h
  simpa using h1

theorem mode_cases (p : Mode M) : (∃ i, p = up i) ∨ ∃ i, p = down i := by
  rcases h : modeEquiv p with i | i
  · exact Or.inl ⟨i, modeEquiv.injective h⟩
  · exact Or.inr ⟨i, modeEquiv.injective h⟩

theorem sum_mode {β : Type*} [AddCommMonoid β] (f : Mode M → β) :
    ∑ p, f p = ∑ i, f (up i) + ∑ i, f (down i) :=
  ((Equiv.sum_comp (modeEquiv (M := M)).symm f).symm).trans (Fintype.sum_sum_type _)

section SpinBlock

variable (A B : Matrix (Fin M) (Fin M) ℂ)

@[simp] theorem spinBlock_up_up (i j : Fin M) : spinBlock A B (up i) (up j) = A i j := rfl

@[simp] theorem spinBlock_down_down (i j : Fin M) : spinBlock A B (down i) (down j) = B i j := rfl

@[simp] theorem spinBlock_up_down (i j : Fin M) : spinBlock A B (up i) (down j) = 0 := rfl

@[simp] theorem spinBlock_down_up (i j : Fin M) : spinBlock A B (down i) (up j) = 0 := rfl

theorem spinBlock_ext {X Y : Matrix (Mode M) (Mode M) ℂ}
    (h1 : ∀ i j, X (up i) (up j) = Y (up i) (up j))
        (h2 : ∀ i j, X (up i) (down j) = Y (up i) (down j))
    (h3 : ∀ i j, X (down i) (up j) = Y (down i) (up j))
    (h4 : ∀ i j, X (down i) (down j) = Y (down i) (down j)) : X = Y := by
  ext p q
  rcases mode_cases p with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases mode_cases q with ⟨j, rfl⟩ | ⟨j, rfl⟩
  exacts [h1 i j, h2 i j, h3 i j, h4 i j]

variable {A B}

theorem spinBlock_mul (A' B' : Matrix (Fin M) (Fin M) ℂ) :
    spinBlock A B * spinBlock A' B' = spinBlock (A * A') (B * B') := by
  apply spinBlock_ext <;> intro i j <;> rw [Matrix.mul_apply, sum_mode] <;>
    simp [Matrix.mul_apply]

theorem spinBlock_one : spinBlock (1 : Matrix (Fin M) (Fin M) ℂ) 1 = 1 := by
  apply spinBlock_ext <;> intro i j
  · simp [Matrix.one_apply, up_injective.eq_iff]
  · simp [(up_ne_down i j)]
  · simp [(up_ne_down j i).symm]
  · simp [Matrix.one_apply, down_injective.eq_iff]

theorem spinBlock_diagonal (a b : Fin M → ℂ) :
    spinBlock (diagonal a) (diagonal b)
      = diagonal fun p => Sum.elim a b (modeEquiv p) := by
  apply spinBlock_ext <;> intro i j
  · by_cases h : i = j
    · subst h
      simp
    · simp [h, up_injective.ne h]
  · simp [(up_ne_down i j)]
  · simp [(up_ne_down j i).symm]
  · by_cases h : i = j
    · subst h
      simp
    · simp [h, down_injective.ne h]

theorem spinBlock_pow (k : ℕ) : spinBlock A B ^ k = spinBlock (A ^ k) (B ^ k) := by
  induction k with
  | zero => simp [spinBlock_one]
  | succ k ih => rw [pow_succ, ih, spinBlock_mul, ← pow_succ, ← pow_succ]

theorem exp_spinBlock : exp (spinBlock A B) = spinBlock (exp A) (exp B) := by
  have h0 : HasSum (fun k : ℕ => (k ! : ℂ)⁻¹ * 0) 0 := by
    simp only [mul_zero]
    exact hasSum_zero
  apply spinBlock_ext <;> intro i j
  · have h := hasSum_exp_apply (spinBlock A B) (up i) (up j)
    simp only [spinBlock_pow, spinBlock_up_up] at h
    exact h.unique (hasSum_exp_apply A i j)
  · have h := hasSum_exp_apply (spinBlock A B) (up i) (down j)
    simp only [spinBlock_pow, spinBlock_up_down] at h
    exact h.unique h0
  · have h := hasSum_exp_apply (spinBlock A B) (down i) (up j)
    simp only [spinBlock_pow, spinBlock_down_up] at h
    exact h.unique h0
  · have h := hasSum_exp_apply (spinBlock A B) (down i) (down j)
    simp only [spinBlock_pow, spinBlock_down_down] at h
    exact h.unique (hasSum_exp_apply B i j)

theorem det_one_add_spinBlock : det (1 + spinBlock A B) = det (1 + A) * det (1 + B) := by
  have h1 : 1 + spinBlock A B
      = (fromBlocks (1 + A) 0 0 (1 + B)).submatrix modeEquiv modeEquiv := by
    rw [← spinBlock_one]
    apply spinBlock_ext <;> intro i j <;> simp
  rw [h1, det_submatrix_equiv_self, det_fromBlocks_zero₂₁]

theorem spinBlock_prod_ofFn {L : ℕ} (F G : Fin L → Matrix (Fin M) (Fin M) ℂ) :
    (List.ofFn fun l => spinBlock (F l) (G l)).prod
      = spinBlock (List.ofFn F).prod (List.ofFn G).prod := by
  induction L with
  | zero => simp [spinBlock_one]
  | succ L ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
      List.prod_cons, ih, spinBlock_mul]

end SpinBlock

section Quadratic

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

theorem quadratic_add (A B : Matrix ι ι ℂ) : quadratic (A + B) = quadratic A + quadratic B := by
  unfold quadratic
  simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]

theorem quadratic_smul (c : ℂ) (A : Matrix ι ι ℂ) : quadratic (c • A) = c • quadratic A := by
  unfold quadratic
  simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

theorem quadratic_one_eq : quadratic (1 : Matrix ι ι ℂ) = ∑ p, number p := by
  unfold quadratic number
  simp [Matrix.one_apply]

theorem hopping_eq (T : Matrix (Fin M) (Fin M) ℂ) : hopping T = quadratic (spinBlock T T) := by
  unfold hopping quadratic
  rw [sum_mode]
  simp only [sum_mode (M := M), spinBlock_up_up, spinBlock_up_down, spinBlock_down_up,
    spinBlock_down_down, zero_smul, Finset.sum_const_zero, add_zero, zero_add, smul_add,
    Finset.sum_add_distrib]

theorem implements_ofFn {L : ℕ} {B : Fin L → Matrix ι ι ℂ} {G : Fin L → Op ι}
    (h : ∀ l, Implements (B l) (G l)) :
    Implements (List.ofFn B).prod (List.ofFn G).prod := by
  induction L with
  | zero => simpa using implements_one
  | succ L ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
    exact (h 0).mul (ih fun l => h l.succ)

end Quadratic

theorem hoppingPart_eq (T : Matrix (Fin M) (Fin M) ℝ) (μ : ℝ) :
    hoppingPart T μ = ((μ * M : ℝ) : ℂ) • 1
      + quadratic (spinBlock (T.map Complex.ofReal) (T.map Complex.ofReal) + (-(μ : ℂ)) • 1) := by
  unfold hoppingPart
  rw [hopping_eq, quadratic_add, quadratic_smul, quadratic_one_eq, sum_mode, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ]
  push_cast
  module

/-- The one-body factor of a slice is implemented by its one-particle matrix. -/
theorem exp_hoppingPart (T : Matrix (Fin M) (Fin M) ℝ) (μ τ : ℝ) :
    exp (-(τ : ℂ) • hoppingPart T μ) = Complex.exp (-(τ * μ * M : ℝ))
      • exp (quadratic (spinBlock (-(τ : ℂ) • T.map Complex.ofReal + ((τ * μ : ℝ) : ℂ) • 1)
          (-(τ : ℂ) • T.map Complex.ofReal + ((τ * μ : ℝ) : ℂ) • 1))) := by
  have h1 : spinBlock (-(τ : ℂ) • T.map Complex.ofReal + ((τ * μ : ℝ) : ℂ) • 1)
      (-(τ : ℂ) • T.map Complex.ofReal + ((τ * μ : ℝ) : ℂ) • 1)
      = -(τ : ℂ) • (spinBlock (T.map Complex.ofReal) (T.map Complex.ofReal)
          + (-(μ : ℂ)) • 1) := by
    rw [← spinBlock_one]
    apply spinBlock_ext <;> intro i j <;> simp <;> ring
  rw [h1, quadratic_smul, ← exp_smul_one_add, hoppingPart_eq, smul_add, smul_smul]
  congr 3
  push_cast
  ring

/-- The interaction is diagonal in the occupation basis. -/
theorem interactionPart_eq (U : ℝ) : interactionPart M U = diagonal fun s : Config (Mode M) =>
    (U : ℂ) * ∑ i, (((s (up i) : ℕ) : ℂ) - 1 / 2) * (((s (down i) : ℕ) : ℂ) - 1 / 2) := by
  have h1 : ∀ p : Mode M, number p - (1 / 2 : ℂ) • (1 : Op (Mode M))
      = diagonal fun s : Config (Mode M) => ((s p : ℕ) : ℂ) - 1 / 2 := fun p => by
    rw [number_eq]
    ext s t
    by_cases h : s = t
    · subst h
      simp
    · simp [h]
  unfold interactionPart
  simp only [h1, diagonal_mul_diagonal]
  ext s t
  rw [Matrix.smul_apply, Matrix.sum_apply]
  by_cases h : s = t
  · subst h
    simp
  · simp [h]

theorem exp_interactionPart (U τ : ℝ) :
    exp (-(τ : ℂ) • interactionPart M U) = diagonal fun s : Config (Mode M) =>
      ∏ i, Complex.exp (-(τ * U : ℝ)
        * ((((s (up i) : ℕ) : ℂ) - 1 / 2) * (((s (down i) : ℕ) : ℂ) - 1 / 2))) := by
  rw [interactionPart_eq, ← diagonal_smul, Matrix.exp_diagonal]
  congr 1
  funext s
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, ← Complex.exp_sum]
  congr 1
  rw [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  push_cast
  ring

theorem hoppingPart_isHermitian {T : Matrix (Fin M) (Fin M) ℝ} (hT : T.IsSymm) (μ : ℝ) :
    (hoppingPart T μ).IsHermitian := by
  unfold Matrix.IsHermitian
  have h1 : (spinBlock (T.map Complex.ofReal) (T.map Complex.ofReal))ᴴ
      = spinBlock (T.map Complex.ofReal) (T.map Complex.ofReal) := by
    apply spinBlock_ext <;> intro i j <;> simp [conjTranspose_apply, hT.apply]
  rw [hoppingPart_eq, conjTranspose_add, conjTranspose_smul, conjTranspose_one,
    quadratic_conjTranspose, conjTranspose_add, h1, conjTranspose_smul, conjTranspose_one]
  simp

theorem interactionPart_isHermitian (U : ℝ) : (interactionPart M U).IsHermitian := by
  rw [interactionPart_eq]
  refine isHermitian_diagonal_iff.2 fun s => ?_
  rw [isSelfAdjoint_iff, Complex.star_def, map_mul, Complex.conj_ofReal, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [conj_two]

theorem centeredHubbard_isHermitian {T : Matrix (Fin M) (Fin M) ℝ} (hT : T.IsSymm) (μ U : ℝ) :
    (centeredHubbard T μ U).IsHermitian :=
  (hoppingPart_isHermitian hT μ).add (interactionPart_isHermitian U)

/-- The sliced partition functions converge to the partition function. -/
theorem slicedPartitionFunction_trace_eq (T : Matrix (Fin M) (Fin M) ℝ) (β μ U : ℝ) (L : ℕ) :
    slicedPartitionFunction T β μ U L
      = trace ((exp ((1 / (L : ℂ)) • (-(β : ℂ) • hoppingPart T μ))
          * exp ((1 / (L : ℂ)) • (-(β : ℂ) • interactionPart M U))) ^ L) := by
  unfold slicedPartitionFunction
  have h : -((β / L : ℝ) : ℂ) = 1 / (L : ℂ) * -(β : ℂ) := by
    push_cast
    ring
  rw [h, mul_smul, mul_smul]

end SignFloor
