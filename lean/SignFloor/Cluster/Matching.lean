/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SignFloor.Cluster.Identity

/-!
# Floors for matchings and for two dimers
-/

@[expose] public section

open Matrix
open scoped Kronecker

namespace SignFloor

section Bloch

variable {A : Type*} [Fintype A] [DecidableEq A]

theorem onSite_mul_same (a : A) (x y : Matrix (Fin 2) (Fin 2) ℂ) :
    onSite a x * onSite a y = onSite a (x * y) := by
  unfold onSite
  rw [tensor_mul]
  congr 1
  funext k
  by_cases hk : k = a
  · subst hk
    simp
  · simp [Pi.mulSingle_eq_of_ne hk]

theorem onSite_one (a : A) : onSite a 1 = 1 := by
  unfold onSite
  rw [Pi.mulSingle_one]
  exact tensor_one

theorem pauli_combination_sq (n : Fin 3 → ℝ) :
    (∑ μ, (n μ : ℂ) • pauli μ) * (∑ μ, (n μ : ℂ) • pauli μ)
      = ((∑ μ, n μ ^ 2 : ℝ) : ℂ) • 1 := by
  ext a b
  simp only [Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases a <;> fin_cases b <;> simp [pauli] <;> ring_nf <;> simp <;> ring

/-- A Hermitian matrix whose square is `c` has diagonal entries of modulus at most `√c`. -/
theorem diag_sq_le {n : Type*} [Fintype n] {X : Matrix n n ℂ} (hX : X.IsHermitian) (α : n) :
    (X α α).re ^ 2 ≤ ((X * X) α α).re := by
  have h : ((X * X) α α).re = ∑ β, ‖X α β‖ ^ 2 := by
    rw [Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [← hX.apply β α, RCLike.star_def, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  rw [h]
  refine le_trans ?_ (Finset.single_le_sum (f := fun β => ‖X α β‖ ^ 2) (fun β _ => sq_nonneg _)
    (Finset.mem_univ α))
  rw [← sq_abs (X α α).re]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2

/-- The reduced Bloch vectors lie in the unit ball. -/
theorem bloch_sq_le {U : Op A} (hU : U ∈ unitaryGroup (Config A) ℂ) (a : A) (α : Config A) :
    ∑ μ, bloch U a α μ ^ 2 ≤ 1 := by
  set r := ∑ μ, bloch U a α μ ^ 2 with hr
  let x : Matrix (Fin 2) (Fin 2) ℂ := ∑ μ, (bloch U a α μ : ℂ) • pauli μ
  have hx : x.IsHermitian := by
    unfold Matrix.IsHermitian
    simp only [x, conjTranspose_sum, conjTranspose_smul, (pauli_isHermitian _).eq]
    simp
  have h1 : rotated U (onSite a x) * rotated U (onSite a x) = (r : ℂ) • 1 := by
    rw [← rotated_mul hU, onSite_mul_same, pauli_combination_sq, ← hr]
    change rotated U (onSiteLin a ((r : ℂ) • 1)) = _
    rw [map_smul]
    change rotated U ((r : ℂ) • onSite a 1) = _
    rw [onSite_one, rotated_smul]
    unfold rotated
    rw [mul_one, show Uᴴ * U = 1 from mem_unitaryGroup_iff'.1 hU]
  have h2 : (rotated U (onSite a x) α α).re = r := by
    change (rotated U (onSiteLin a x) α α).re = r
    simp only [x, map_sum, map_smul, rotated_sum, rotated_smul, Matrix.sum_apply,
      Matrix.smul_apply, Complex.re_sum, smul_eq_mul, Complex.re_ofReal_mul]
    rw [hr]
    exact Finset.sum_congr rfl fun μ _ => (sq _).symm
  have h3 := diag_sq_le (rotated_isHermitian U (onSite_isHermitian a hx)) α
  rw [h1, h2] at h3
  simp at h3
  have hr0 : 0 ≤ r := Finset.sum_nonneg fun μ _ => sq_nonneg _
  by_contra hc
  push Not at hc
  nlinarith

theorem trace_gram (U : Op A) (a a' : A) : trace (gram U a a')
    = 1 / 2 ^ Fintype.card A * ∑ α, ∑ μ, bloch U a α μ * bloch U a' α μ := by
  have h : ∀ μ, diag (gram U a a') μ
      = 1 / 2 ^ Fintype.card A * ∑ α, bloch U a α μ * bloch U a' α μ := fun μ => rfl
  unfold trace
  rw [Finset.sum_congr rfl fun μ _ => h μ, ← Finset.mul_sum, Finset.sum_comm]

theorem trace_gram_le {U : Op A} (hU : U ∈ unitaryGroup (Config A) ℂ) (a : A) :
    trace (gram U a a) ≤ 1 := by
  rw [trace_gram]
  have h1 : ∑ α : Config A, ∑ μ, bloch U a α μ * bloch U a α μ ≤ 2 ^ Fintype.card A := by
    refine (Finset.sum_le_card_nsmul _ _ 1 fun α _ => ?_).trans (le_of_eq ?_)
    · refine le_trans (le_of_eq ?_) (bloch_sq_le hU a α)
      exact Finset.sum_congr rfl fun μ _ => (sq _).symm
    · rw [Finset.card_univ]
      simp
  rw [one_div_mul_eq_div, div_le_one (by positivity)]
  exact h1

theorem trace_gram_self_nonneg (U : Op A) (a : A) : 0 ≤ trace (gram U a a) := by
  rw [trace_gram]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun μ _ =>
    mul_self_nonneg _)

end Bloch

section Expansion

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem bond_sum_eq (J : A → B → ℝ) (f : A → A → Matrix (Fin 3) (Fin 3) ℝ)
    (g : B → B → Matrix (Fin 3) (Fin 3) ℝ) :
    ∑ x : (A × B) × Fin 3, ∑ y : (A × B) × Fin 3,
        J x.1.1 x.1.2 * J y.1.1 y.1.2 * (f x.1.1 y.1.1 x.2 y.2 * g x.1.2 y.1.2 x.2 y.2)
      = ∑ a, ∑ a', ∑ b, ∑ b', J a b * J a' b' * trace (f a a' * (g b b')ᵀ) := by
  have h2 : ∀ a a' : A, ∀ b b' : B, trace (f a a' * (g b b')ᵀ)
      = ∑ μ, ∑ ν, f a a' μ ν * g b b' μ ν := by
    intro a a' b b'
    unfold trace
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [diag_apply, Matrix.mul_apply]
    rfl
  simp only [h2, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h3 : ∀ F : B → Fin 3 → A → B → Fin 3 → ℝ,
      ∑ b, ∑ μ, ∑ a', ∑ b', ∑ ν, F b μ a' b' ν = ∑ a', ∑ b, ∑ b', ∑ μ, ∑ ν, F b μ a' b' ν := by
    intro F
    calc _ = ∑ b, ∑ a', ∑ μ, ∑ b', ∑ ν, F b μ a' b' ν :=
          Finset.sum_congr rfl fun b _ => Finset.sum_comm
      _ = ∑ a', ∑ b, ∑ μ, ∑ b', ∑ ν, F b μ a' b' ν := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
  rw [h3]

/-- The quadratic Gram term is a sum of squares over pairs of basis states. -/
theorem gram_quadratic (J : A → B → ℝ) (UA : Op A) (UB : Op B) :
    ∑ a, ∑ a', ∑ b, ∑ b', J a b * J a' b' * trace (gram UA a a' * (gram UB b b')ᵀ)
      = 1 / (2 ^ Fintype.card A * 2 ^ Fintype.card B) * ∑ α, ∑ β,
        (∑ a, ∑ b, J a b * (bloch UA a α ⬝ᵥ bloch UB b β)) ^ 2 := by
  rw [← bond_sum_eq]
  have h1 : ∀ α β, ∑ a, ∑ b, J a b * (bloch UA a α ⬝ᵥ bloch UB b β)
      = ∑ x : (A × B) × Fin 3, J x.1.1 x.1.2 * (bloch UA x.1.1 α x.2 * bloch UB x.1.2 β x.2) := by
    intro α β
    simp only [Fintype.sum_prod_type, dotProduct, Finset.mul_sum]
  simp only [h1, sq, Finset.sum_mul_sum]
  have h2 : ∀ F : Config A → Config B → (A × B) × Fin 3 → (A × B) × Fin 3 → ℝ,
      ∑ α, ∑ β, ∑ x, ∑ y, F α β x y = ∑ x, ∑ y, ∑ α, ∑ β, F α β x y := by
    intro F
    calc _ = ∑ α, ∑ x, ∑ β, ∑ y, F α β x y := Finset.sum_congr rfl fun α _ => Finset.sum_comm
      _ = ∑ x, ∑ α, ∑ β, ∑ y, F α β x y := Finset.sum_comm
      _ = ∑ x, ∑ α, ∑ y, ∑ β, F α β x y := Finset.sum_congr rfl fun x _ =>
          Finset.sum_congr rfl fun α _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun x _ => Finset.sum_comm
  rw [h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h3 : ∑ α, ∑ β, J x.1.1 x.1.2 * (bloch UA x.1.1 α x.2 * bloch UB x.1.2 β x.2)
        * (J y.1.1 y.1.2 * (bloch UA y.1.1 α y.2 * bloch UB y.1.2 β y.2))
      = J x.1.1 x.1.2 * J y.1.1 y.1.2 * ((∑ α, bloch UA x.1.1 α x.2 * bloch UA y.1.1 α y.2)
        * ∑ β, bloch UB x.1.2 β x.2 * bloch UB y.1.2 β y.2) := by
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ => by ring
  rw [h3]
  unfold gram
  field_simp

theorem trace_delta (p q : Prop) [Decidable p] [Decidable q] (G G' : Matrix (Fin 3) (Fin 3) ℝ) :
    trace (((if p then 1 else 0) - G) * ((if q then 1 else 0) - G')ᵀ)
      = (if p then if q then 3 else 0 else 0) - (if p then trace G' else 0)
        - (if q then trace G else 0) + trace (G * G'ᵀ) := by
  have h3 : trace (1 : Matrix (Fin 3) (Fin 3) ℝ) = 3 := by simp
  rw [transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub,
    trace_sub]
  by_cases hp : p <;> by_cases hq : q <;> simp only [hp, hq, if_true, if_false, transpose_one,
    transpose_zero, one_mul, mul_one, zero_mul, mul_zero, trace_zero, trace_transpose, h3] <;> ring

theorem delta_sum_one (J : A → B → ℝ) :
    ∑ a, ∑ a', ∑ b, ∑ b', J a b * J a' b' * (if a = a' then if b = b' then (3 : ℝ) else 0 else 0)
      = 3 * ∑ a, ∑ b, J a b ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a (fun a' _ h => by simp [Ne.symm h]) (by simp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single b (fun b' _ h => by simp [Ne.symm h]) (by simp)]
  simp
  ring

theorem delta_sum_two (J : A → B → ℝ) (g : B → B → ℝ) :
    ∑ a, ∑ a', ∑ b, ∑ b', J a b * J a' b' * (if a = a' then g b b' else 0)
      = ∑ a, ∑ b, ∑ b', J a b * J a b' * g b b' := by
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a (fun a' _ h => by simp [Ne.symm h]) (by simp)]
  simp

theorem delta_sum_three (J : A → B → ℝ) (f : A → A → ℝ) :
    ∑ a, ∑ a', ∑ b, ∑ b', J a b * J a' b' * (if b = b' then f a a' else 0)
      = ∑ b, ∑ a, ∑ a', J a b * J a' b * f a a' := by
  have h : ∀ a a', ∑ b, ∑ b', J a b * J a' b' * (if b = b' then f a a' else 0)
      = ∑ b, J a b * J a' b * f a a' := by
    intro a a'
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single b (fun b' _ h => by simp [Ne.symm h]) (by simp)]
    simp
  calc _ = ∑ a, ∑ a', ∑ b, J a b * J a' b * f a a' :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => h a a'
    _ = ∑ a, ∑ b, ∑ a', J a b * J a' b * f a a' :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem bond_trace_sum (J : A → B → ℝ) (f : A → A → Matrix (Fin 3) (Fin 3) ℝ)
    (g : B → B → Matrix (Fin 3) (Fin 3) ℝ) :
    ∑ a, ∑ a', ∑ b, ∑ b', J a b * J a' b' *
        trace (((if a = a' then 1 else 0) - f a a') * ((if b = b' then 1 else 0) - g b b')ᵀ)
      = 3 * ∑ a, ∑ b, J a b ^ 2 - ∑ a, ∑ b, ∑ b', J a b * J a b' * trace (g b b')
        - ∑ b, ∑ a, ∑ a', J a b * J a' b * trace (f a a')
        + ∑ a, ∑ a', ∑ b, ∑ b', J a b * J a' b' * trace (f a a' * (g b b')ᵀ) := by
  simp only [trace_delta, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [delta_sum_one, delta_sum_two J fun b b' => trace (g b b'),
    delta_sum_three J fun a a' => trace (f a a')]

/-- The Frobenius weight of any set of bonds in terms of traces of the Gram blocks. -/
theorem frobeniusSq_expand (J : A → B → ℝ) {UA : Op A} {UB : Op B}
    (hA : UA ∈ unitaryGroup (Config A) ℂ) (hB : UB ∈ unitaryGroup (Config B) ℂ) :
    1 / (2 ^ Fintype.card A * 2 ^ Fintype.card B) * frobeniusSq (flipPart J UA UB)
      = 1 / 16 * (3 * ∑ a, ∑ b, J a b ^ 2
        - ∑ a, ∑ b, ∑ b', J a b * J a b' * trace (gram UB b b')
        - ∑ b, ∑ a, ∑ a', J a b * J a' b * trace (gram UA a a')
        + 1 / (2 ^ Fintype.card A * 2 ^ Fintype.card B) * ∑ α, ∑ β,
          (∑ a, ∑ b, J a b * (bloch UA a α ⬝ᵥ bloch UB b β)) ^ 2) := by
  rw [frobeniusSq_flipPart J hA hB, ← gram_quadratic, bond_trace_sum J (gram UA) (gram UB)]

end Expansion

end SignFloor
