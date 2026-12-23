/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SignFloor.Defs
public import SignFloor.Ceiling

/-!
# The Bloch--Gram identity
-/

@[expose] public section

open Matrix
open scoped Kronecker

namespace SignFloor

section Inner

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The Hilbert--Schmidt inner product. -/
noncomputable def hs (X Y : Matrix m n ℂ) : ℂ := ∑ p, ∑ q, (starRingEnd ℂ) (X p q) * Y p q

theorem hs_self (X : Matrix m n ℂ) : hs X X = (frobeniusSq X : ℂ) := by
  unfold hs frobeniusSq
  push_cast
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

theorem hs_eq_trace (X Y : Matrix m n ℂ) : hs X Y = trace (Xᴴ * Y) := by
  unfold hs trace
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [diag_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun p _ => by rw [conjTranspose_apply]; rfl

theorem hs_sum_right {ι : Type*} (s : Finset ι) (X : Matrix m n ℂ) (Y : ι → Matrix m n ℂ) :
    hs X (∑ k ∈ s, Y k) = ∑ k ∈ s, hs X (Y k) := by
  simp only [hs_eq_trace, Matrix.mul_sum, trace_sum]

theorem hs_sum_left {ι : Type*} (s : Finset ι) (X : ι → Matrix m n ℂ) (Y : Matrix m n ℂ) :
    hs (∑ k ∈ s, X k) Y = ∑ k ∈ s, hs (X k) Y := by
  simp only [hs_eq_trace, conjTranspose_sum, Matrix.sum_mul, trace_sum]

theorem hs_smul_right (c : ℂ) (X Y : Matrix m n ℂ) : hs X (c • Y) = c * hs X Y := by
  simp only [hs_eq_trace, Matrix.mul_smul, trace_smul, smul_eq_mul]

theorem hs_smul_left (c : ℝ) (X Y : Matrix m n ℂ) : hs ((c : ℂ) • X) Y = c * hs X Y := by
  simp only [hs_eq_trace, conjTranspose_smul, Matrix.smul_mul, trace_smul, smul_eq_mul]
  simp

theorem hs_kronecker {m' n' : Type*} [Fintype m'] [Fintype n'] (X Y : Matrix m n ℂ)
    (X' Y' : Matrix m' n' ℂ) : hs (X ⊗ₖ X') (Y ⊗ₖ Y') = hs X Y * hs X' Y' := by
  rw [hs_eq_trace, conjTranspose_kronecker, ← mul_kronecker_mul, trace_kronecker, ← hs_eq_trace,
    ← hs_eq_trace]

end Inner

section OffDiagonal

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The off-diagonal part of a matrix. -/
def offDiag (X : Matrix n n ℂ) : Matrix n n ℂ := fun p q => if p = q then 0 else X p q

theorem hs_offDiag (X Y : Matrix n n ℂ) :
    hs (offDiag X) (offDiag Y) = hs X Y - ∑ p, (starRingEnd ℂ) (X p p) * Y p p := by
  unfold hs
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.add_sum_erase Finset.univ (fun q => (starRingEnd ℂ) (X p q) * Y p q)
    (Finset.mem_univ p), add_sub_cancel_left, ← Finset.add_sum_erase Finset.univ _
    (Finset.mem_univ p)]
  simp only [offDiag, if_true, map_zero, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [ite_eq_right (Finset.ne_of_mem_erase hq).symm, ite_eq_right (Finset.ne_of_mem_erase hq).symm]

end OffDiagonal

section Gram

variable {A : Type*} [Fintype A] [DecidableEq A]

theorem rotatedPauli_isHermitian (U : Op A) (a : A) (μ : Fin 3) :
    (rotatedPauli U a μ).IsHermitian :=
  rotated_isHermitian U (onSite_isHermitian a (pauli_isHermitian μ))

theorem rotatedPauli_diag (U : Op A) (a : A) (μ : Fin 3) (α : Config A) :
    rotatedPauli U a μ α α = (bloch U a α μ : ℂ) :=
  (Complex.conj_eq_iff_re.1 ((rotatedPauli_isHermitian U a μ).apply α α)).symm

theorem pauli_mul_trace (μ ν : Fin 3) :
    trace (pauli μ * pauli ν) = if μ = ν then 2 else 0 := by
  fin_cases μ <;> fin_cases ν <;>
    simp [pauli, trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

theorem trace_onSite (a : A) (x : Matrix (Fin 2) (Fin 2) ℂ) :
    trace (onSite a x) * 2 = 2 ^ Fintype.card A * trace x := by
  unfold onSite
  rw [trace_tensor, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
    Pi.mulSingle_eq_same, Finset.prod_congr rfl fun k hk => by
      rw [Pi.mulSingle_eq_of_ne (Finset.ne_of_mem_erase hk)]]
  have h : trace (1 : Matrix (Fin 2) (Fin 2) ℂ) = 2 := by simp
  rw [h, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
  have h2 : (2 : ℂ) ^ Fintype.card A = 2 ^ (Fintype.card A - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (Fintype.card_pos_iff.2 ⟨a⟩)]
  rw [h2]
  ring

theorem hs_onSite_pauli (a a' : A) (μ ν : Fin 3) :
    trace (onSite a (pauli μ) * onSite a' (pauli ν))
      = if a = a' ∧ μ = ν then 2 ^ Fintype.card A else 0 := by
  by_cases h : a = a'
  · subst h
    have h1 : onSite a (pauli μ) * onSite a (pauli ν) = onSite a (pauli μ * pauli ν) := by
      unfold onSite
      rw [tensor_mul]
      congr 1
      funext k
      by_cases hk : k = a
      · subst hk
        simp
      · simp [Pi.mulSingle_eq_of_ne hk]
    have h2 := trace_onSite a (pauli μ * pauli ν)
    rw [pauli_mul_trace] at h2
    rw [h1]
    by_cases h3 : μ = ν
    · simp only [h3, if_true, and_self] at h2 ⊢
      exact mul_right_cancel₀ two_ne_zero h2
    · simp only [h3, if_false, and_false, mul_zero] at h2 ⊢
      exact (mul_eq_zero.1 h2).resolve_right two_ne_zero
  · rw [trace_onSite_mul h, ite_eq_right (fun hc => h hc.1)]

theorem hs_rotatedPauli {U : Op A} (hU : U ∈ unitaryGroup (Config A) ℂ) (a a' : A) (μ ν : Fin 3) :
    hs (rotatedPauli U a μ) (rotatedPauli U a' ν)
      = if a = a' ∧ μ = ν then 2 ^ Fintype.card A else 0 := by
  rw [hs_eq_trace, (rotatedPauli_isHermitian U a μ).eq, ← hs_onSite_pauli]
  unfold rotatedPauli
  rw [← rotated_mul hU]
  unfold rotated
  rw [trace_mul_comm, ← mul_assoc, show U * Uᴴ = 1 from mem_unitaryGroup_iff.1 hU, one_mul]

/-- The inner products of the off-diagonal parts are given by the Bloch--Gram matrix. -/
theorem hs_offDiag_rotatedPauli {U : Op A} (hU : U ∈ unitaryGroup (Config A) ℂ) (a a' : A)
    (μ ν : Fin 3) : hs (offDiag (rotatedPauli U a μ)) (offDiag (rotatedPauli U a' ν))
      = ((2 ^ Fintype.card A * (((if a = a' then 1 else 0 : Matrix (Fin 3) (Fin 3) ℝ)
          - gram U a a') μ ν) : ℝ) : ℂ) := by
  rw [hs_offDiag, hs_rotatedPauli hU]
  have h1 : ∑ α, (starRingEnd ℂ) (rotatedPauli U a μ α α) * rotatedPauli U a' ν α α
      = ((∑ α, bloch U a α μ * bloch U a' α ν : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [rotatedPauli_diag, rotatedPauli_diag, Complex.conj_ofReal, Complex.ofReal_mul]
  have h2 : (2 : ℝ) ^ Fintype.card A * gram U a a' μ ν
      = ∑ α, bloch U a α μ * bloch U a' α ν := by
    unfold gram
    rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul]
  rw [h1, Matrix.sub_apply, mul_sub, h2, Complex.ofReal_sub]
  congr 1
  by_cases h : a = a'
  · by_cases h3 : μ = ν
    · subst h3
      simp [h]
    · simp [h, h3]
  · simp [h]

end Gram

section Identity

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem twoClusterFlip_kronecker {m n : Type*} [DecidableEq m] [DecidableEq n]
    (X : Matrix m m ℂ) (Y : Matrix n n ℂ) :
    twoClusterFlip (X ⊗ₖ Y) = offDiag X ⊗ₖ offDiag Y := by
  ext p q
  simp only [twoClusterFlip, offDiag, kroneckerMap_apply]
  by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;> simp [h1, h2]

/-- The operator `H_{AB}^{(2)}` as a sum over bonds. -/
theorem flipPart_eq (J : A → B → ℝ) (UA : Op A) (UB : Op B) : flipPart J UA UB
    = ∑ x : (A × B) × Fin 3, ((1 / 4 * J x.1.1 x.1.2 : ℝ) : ℂ) •
        (offDiag (rotatedPauli UA x.1.1 x.2) ⊗ₖ offDiag (rotatedPauli UB x.1.2 x.2)) := by
  have h1 : rotated (UA ⊗ₖ UB) (clusterCoupling J)
      = ∑ x : (A × B) × Fin 3, ((1 / 4 * J x.1.1 x.1.2 : ℝ) : ℂ) •
        (rotatedPauli UA x.1.1 x.2 ⊗ₖ rotatedPauli UB x.1.2 x.2) := by
    unfold clusterCoupling
    simp only [rotated_sum, rotated_smul]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    have h2 : rotated (UA ⊗ₖ UB) (spin a μ ⊗ₖ spin b μ)
        = (1 / 4 : ℂ) • (rotatedPauli UA a μ ⊗ₖ rotatedPauli UB b μ) := by
      unfold spin rotatedPauli rotated
      rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul]
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_kronecker, kronecker_smul, smul_smul]
      norm_num
    rw [h2, smul_smul]
    congr 1
    push_cast
    ring
  unfold flipPart
  rw [h1]
  ext p q
  simp only [twoClusterFlip, Matrix.sum_apply, Matrix.smul_apply]
  split_ifs with h
  · refine Finset.sum_congr rfl fun x _ => ?_
    simp [offDiag, h.1, h.2]
  · symm
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [← twoClusterFlip_kronecker]
    simp only [twoClusterFlip, ite_eq_right h, smul_zero]

/-- The Bloch--Gram identity for the squared Frobenius norm. -/
theorem frobeniusSq_flipPart (J : A → B → ℝ) {UA : Op A} {UB : Op B}
    (hA : UA ∈ unitaryGroup (Config A) ℂ) (hB : UB ∈ unitaryGroup (Config B) ℂ) :
    1 / (2 ^ Fintype.card A * 2 ^ Fintype.card B) * frobeniusSq (flipPart J UA UB)
      = 1 / 16 * ∑ a, ∑ a', ∑ b, ∑ b', J a b * J a' b' *
        trace (((if a = a' then 1 else 0) - gram UA a a')
          * ((if b = b' then 1 else 0) - gram UB b b')ᵀ) := by
  have h1 : frobeniusSq (flipPart J UA UB) = ∑ x : (A × B) × Fin 3, ∑ y : (A × B) × Fin 3,
      1 / 16 * (J x.1.1 x.1.2 * J y.1.1 y.1.2) *
        ((2 ^ Fintype.card A * (((if x.1.1 = y.1.1 then 1 else 0 : Matrix (Fin 3) (Fin 3) ℝ)
          - gram UA x.1.1 y.1.1) x.2 y.2)) *
        (2 ^ Fintype.card B * (((if x.1.2 = y.1.2 then 1 else 0 : Matrix (Fin 3) (Fin 3) ℝ)
          - gram UB x.1.2 y.1.2) x.2 y.2))) := by
    apply Complex.ofReal_injective
    rw [← hs_self, flipPart_eq, hs_sum_left, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hs_smul_left, hs_sum_right, Finset.mul_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hs_smul_right, hs_kronecker, hs_offDiag_rotatedPauli hA, hs_offDiag_rotatedPauli hB]
    push_cast
    ring
  have h2 : ∀ a a' : A, ∀ b b' : B, trace (((if a = a' then 1 else 0) - gram UA a a')
          * ((if b = b' then 1 else 0) - gram UB b b')ᵀ)
      = ∑ μ, ∑ ν, (((if a = a' then 1 else 0 : Matrix (Fin 3) (Fin 3) ℝ) - gram UA a a') μ ν)
        * (((if b = b' then 1 else 0 : Matrix (Fin 3) (Fin 3) ℝ) - gram UB b b') μ ν) := by
    intro a a' b b'
    unfold trace
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [diag_apply, Matrix.mul_apply]
    rfl
  rw [h1]
  simp only [h2, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h3 : ∀ f : B → Fin 3 → A → B → Fin 3 → ℝ,
      ∑ b, ∑ μ, ∑ a', ∑ b', ∑ ν, f b μ a' b' ν = ∑ a', ∑ b, ∑ b', ∑ μ, ∑ ν, f b μ a' b' ν := by
    intro f
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun _ => Finset.univ) (by simp)]
    calc _ = ∑ b, ∑ a', ∑ μ, ∑ b', ∑ ν, f b μ a' b' ν := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
      _ = ∑ a', ∑ b, ∑ μ, ∑ b', ∑ ν, f b μ a' b' ν := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
  rw [h3]
  refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun μ _ =>
    Finset.sum_congr rfl fun ν _ => ?_
  field_simp

end Identity

end SignFloor
