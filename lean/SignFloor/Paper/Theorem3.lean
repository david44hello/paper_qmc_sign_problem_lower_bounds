/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SignFloor.Cluster.Fourier

/-!
# Theorem 3, parts (i) to (iii): Frobenius weights under cluster rotations
-/

@[expose] public section

open Matrix
open scoped Kronecker

namespace SignFloor

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- **The Bloch--Gram matrix of a cluster.** The local Bloch vectors have length at most one, the
matrix `G` with blocks `G_{a,a'}` satisfies `0 ≤ G ≤ 1`, its diagonal blocks have trace at most one,
and `G_{a,a'}ᵀ = G_{a',a}`. -/
theorem bloch_gram_bounds {U : Op A} (hU : U ∈ unitaryGroup (Config A) ℂ) :
    (∀ a α, ∑ μ, bloch U a α μ ^ 2 ≤ 1) ∧
    (∀ x : A → Fin 3 → ℝ, 0 ≤ ∑ a, ∑ a', x a ⬝ᵥ gram U a a' *ᵥ x a') ∧
    (∀ x : A → Fin 3 → ℝ, ∑ a, ∑ a', x a ⬝ᵥ gram U a a' *ᵥ x a' ≤ ∑ a, x a ⬝ᵥ x a) ∧
    (∀ a, trace (gram U a a) ≤ 1) ∧ ∀ a a', (gram U a a')ᵀ = gram U a' a := by
  have hG : ∀ x : A → Fin 3 → ℝ, ∑ a, ∑ a', x a ⬝ᵥ gram U a a' *ᵥ x a'
      = 1 / 2 ^ Fintype.card A * ∑ α, (∑ a, x a ⬝ᵥ bloch U a α) ^ 2 := by
    intro x
    have h1 : ∀ a a', x a ⬝ᵥ gram U a a' *ᵥ x a' = 1 / 2 ^ Fintype.card A *
        ∑ α, (x a ⬝ᵥ bloch U a α) * (x a' ⬝ᵥ bloch U a' α) := by
      intro a a'
      simp only [dotProduct, mulVec, gram, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun _ => Finset.univ) (by simp)]
      have : ∀ f : Fin 3 → Fin 3 → Config A → ℝ,
          ∑ ν, ∑ μ, ∑ α, f μ ν α = ∑ α, ∑ ν, ∑ μ, f μ ν α := by
        intro f
        calc _ = ∑ ν, ∑ α, ∑ μ, f μ ν α := Finset.sum_congr rfl fun ν _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
      rw [this]
      exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun ν _ =>
        Finset.sum_congr rfl fun μ _ => by ring
    simp only [h1, ← Finset.mul_sum]
    congr 1
    have h2 : ∀ f : A → A → Config A → ℝ,
        ∑ a, ∑ a', ∑ α, f a a' α = ∑ α, ∑ a, ∑ a', f a a' α := by
      intro f
      calc _ = ∑ a, ∑ α, ∑ a', f a a' α := Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [h2]
    exact Finset.sum_congr rfl fun α _ => by rw [sq, Finset.sum_mul_sum]
  refine ⟨fun a α => bloch_sq_le hU a α, fun x => ?_, fun x => ?_, trace_gram_le hU, fun a a' => ?_⟩
  · rw [hG]
    positivity
  · have h1 : ((∑ a, x a ⬝ᵥ x a - ∑ a, ∑ a', x a ⬝ᵥ gram U a a' *ᵥ x a' : ℝ) : ℂ)
        * 2 ^ Fintype.card A
        = hs (∑ y : A × Fin 3, (x y.1 y.2 : ℂ) • offDiag (rotatedPauli U y.1 y.2))
          (∑ y : A × Fin 3, (x y.1 y.2 : ℂ) • offDiag (rotatedPauli U y.1 y.2)) := by
      rw [hs_sum_left]
      simp only [hs_sum_right, hs_smul_left, hs_smul_right, hs_offDiag_rotatedPauli hU,
        Fintype.sum_prod_type]
      have h2 : ∀ a, x a ⬝ᵥ x a = ∑ a', ∑ μ, ∑ ν, x a μ * x a' ν *
          (if a = a' then 1 else 0 : Matrix (Fin 3) (Fin 3) ℝ) μ ν := by
        intro a
        rw [Finset.sum_eq_single a (fun a' _ h => by simp [Ne.symm h]) (by simp)]
        simp only [if_true, dotProduct]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.sum_eq_single μ (fun ν _ h => by rw [Matrix.one_apply_ne h.symm, mul_zero])
          (by simp), Matrix.one_apply_eq, mul_one]
      have h3 : ∀ a a', x a ⬝ᵥ gram U a a' *ᵥ x a'
          = ∑ μ, ∑ ν, x a μ * x a' ν * gram U a a' μ ν := by
        intro a a'
        simp only [dotProduct, mulVec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
      simp only [h2, h3, ← Finset.sum_sub_distrib, ← mul_sub, ← Matrix.sub_apply]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ν _ => ?_
      push_cast
      ring
    rw [hs_self] at h1
    have h2 : (0 : ℝ) ≤ (∑ a, x a ⬝ᵥ x a - ∑ a, ∑ a', x a ⬝ᵥ gram U a a' *ᵥ x a')
        * 2 ^ Fintype.card A := by
      have h3 : ((∑ a, x a ⬝ᵥ x a - ∑ a, ∑ a', x a ⬝ᵥ gram U a a' *ᵥ x a')
          * 2 ^ Fintype.card A : ℝ) = frobeniusSq (∑ y : A × Fin 3,
            (x y.1 y.2 : ℂ) • offDiag (rotatedPauli U y.1 y.2)) := by
        apply Complex.ofReal_injective
        rw [← h1]
        push_cast
        rfl
      rw [h3]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h4 := nonneg_of_mul_nonneg_left h2 (by positivity)
    linarith
  · ext μ ν
    simp only [transpose_apply, gram]
    congr 1
    exact Finset.sum_congr rfl fun α _ => mul_comm _ _

/-- **Theorem 3 (i).** The exact multi-bond Bloch--Gram identity for two clusters of any size, any
Heisenberg couplings between them and any cluster unitaries. -/
theorem theorem_3_i (J : A → B → ℝ) {UA : Op A} {UB : Op B}
    (hA : UA ∈ unitaryGroup (Config A) ℂ) (hB : UB ∈ unitaryGroup (Config B) ℂ) :
    1 / (2 ^ Fintype.card A * 2 ^ Fintype.card B) * frobeniusSq (flipPart J UA UB)
      = 1 / 16 * ∑ a, ∑ a', ∑ b, ∑ b', J a b * J a' b' *
        trace (((if a = a' then 1 else 0) - gram UA a a')
          * ((if b = b' then 1 else 0) - gram UB b b')ᵀ) :=
  frobeniusSq_flipPart J hA hB

/-- **Theorem 3 (ii).** If the bonds between the clusters form a matching, in particular for a
single bond, the weight equals the sum of the diagonal Gram terms plus a nonnegative quadratic term.
So it is at least `(1/16) ∑ J²`, and it equals `(3/16) ∑ J²` if the diagonal blocks vanish at both
ends of every bond. -/
theorem theorem_3_ii (J : A → B → ℝ) {UA : Op A} {UB : Op B}
    (hA : UA ∈ unitaryGroup (Config A) ℂ) (hB : UB ∈ unitaryGroup (Config B) ℂ)
    (hJ : ∀ a b a' b', J a b ≠ 0 → J a' b' ≠ 0 → (a = a' ↔ b = b')) :
    1 / (2 ^ Fintype.card A * 2 ^ Fintype.card B) * frobeniusSq (flipPart J UA UB)
      = 1 / 16 * ((∑ a, ∑ b, J a b ^ 2 * (3 - trace (gram UA a a) - trace (gram UB b b)))
        + 1 / (2 ^ Fintype.card A * 2 ^ Fintype.card B) * ∑ α, ∑ β,
          (∑ a, ∑ b, J a b * (bloch UA a α ⬝ᵥ bloch UB b β)) ^ 2) ∧
    1 / 16 * ∑ a, ∑ b, J a b ^ 2 * (3 - trace (gram UA a a) - trace (gram UB b b))
      ≤ 1 / (2 ^ Fintype.card A * 2 ^ Fintype.card B) * frobeniusSq (flipPart J UA UB) ∧
    1 / 16 * ∑ a, ∑ b, J a b ^ 2
      ≤ 1 / 16 * ∑ a, ∑ b, J a b ^ 2 * (3 - trace (gram UA a a) - trace (gram UB b b)) ∧
    ((∀ a b, J a b ≠ 0 → gram UA a a = 0 ∧ gram UB b b = 0) →
      1 / (2 ^ Fintype.card A * 2 ^ Fintype.card B) * frobeniusSq (flipPart J UA UB)
        = 3 / 16 * ∑ a, ∑ b, J a b ^ 2) := by
  have h1 : ∑ a, ∑ b, ∑ b', J a b * J a b' * trace (gram UB b b')
      = ∑ a, ∑ b, J a b ^ 2 * trace (gram UB b b) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single b (fun b' _ h => ?_) (by simp)]
    · ring
    · by_cases hb : J a b = 0
      · rw [hb]
        ring
      · by_cases hb' : J a b' = 0
        · rw [hb']
          ring
        · exact absurd ((hJ a b a b' hb hb').1 rfl) (Ne.symm h)
  have h2 : ∑ b, ∑ a, ∑ a', J a b * J a' b * trace (gram UA a a')
      = ∑ a, ∑ b, J a b ^ 2 * trace (gram UA a a) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single a (fun a' _ h => ?_) (by simp)]
    · ring
    · by_cases ha : J a b = 0
      · rw [ha]
        ring
      · by_cases ha' : J a' b = 0
        · rw [ha']
          ring
        · exact absurd ((hJ a b a' b ha ha').2 rfl) (Ne.symm h)
  have h3 : 1 / (2 ^ Fintype.card A * 2 ^ Fintype.card B) * frobeniusSq (flipPart J UA UB)
      = 1 / 16 * ((∑ a, ∑ b, J a b ^ 2 * (3 - trace (gram UA a a) - trace (gram UB b b)))
        + 1 / (2 ^ Fintype.card A * 2 ^ Fintype.card B) * ∑ α, ∑ β,
          (∑ a, ∑ b, J a b * (bloch UA a α ⬝ᵥ bloch UB b β)) ^ 2) := by
    rw [frobeniusSq_expand J hA hB, h1, h2]
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 2
    have : ∑ a, ∑ b, 3 * J a b ^ 2 = ∑ a, ∑ b, J a b ^ 2 * 3 :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_comm _ _
    rw [this]
    ring
  refine ⟨h3, ?_, ?_, fun hG => ?_⟩
  · rw [h3, mul_add]
    have : 0 ≤ 1 / 16 * (1 / (2 ^ Fintype.card A * 2 ^ Fintype.card B) * ∑ α, ∑ β,
        (∑ a, ∑ b, J a b * (bloch UA a α ⬝ᵥ bloch UB b β)) ^ 2) := by positivity
    linarith
  · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_)
      (by norm_num)
    have k1 := trace_gram_le hA a
    have k2 := trace_gram_le hB b
    exact le_mul_of_one_le_right (sq_nonneg _) (by linarith)
  · have hz : ∀ a, gram UA a a = 0 → ∀ α, bloch UA a α = 0 := by
      intro a hGA α
      have k1 := trace_gram UA a a
      rw [hGA, trace_zero] at k1
      have k2 : ∑ α, ∑ μ, bloch UA a α μ * bloch UA a α μ = 0 := by
        rcases mul_eq_zero.1 k1.symm with h | h
        · exact absurd h (by positivity)
        · exact h
      have k3 := (Finset.sum_eq_zero_iff_of_nonneg fun α _ =>
        Finset.sum_nonneg fun μ _ => mul_self_nonneg (bloch UA a α μ)).1 k2 α (Finset.mem_univ α)
      have k4 := (Finset.sum_eq_zero_iff_of_nonneg fun μ _ =>
        mul_self_nonneg (bloch UA a α μ)).1 k3
      funext μ
      exact mul_self_eq_zero.1 (k4 μ (Finset.mem_univ μ))
    have k5 : ∀ a b, J a b ^ 2 * (3 - trace (gram UA a a) - trace (gram UB b b))
        = J a b ^ 2 * 3 := by
      intro a b
      by_cases hJ0 : J a b = 0
      · rw [hJ0]
        ring
      · rw [(hG a b hJ0).1, (hG a b hJ0).2, trace_zero, sub_zero, sub_zero]
    have k6 : ∀ a b α β, J a b * (bloch UA a α ⬝ᵥ bloch UB b β) = 0 := by
      intro a b α β
      by_cases hJ0 : J a b = 0
      · rw [hJ0, zero_mul]
      · rw [hz a (hG a b hJ0).1 α, zero_dotProduct, mul_zero]
    rw [h3]
    simp only [k5, k6, Finset.sum_const_zero, ← Finset.sum_mul, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, add_zero]
    ring

/-- **Theorem 3 (iii).** Two dimers with shared-vertex fans. In the singlet and Fourier basis on `A`
and the computational basis on `B`, the Gram matrix of the total spin of `A` is `diag(4/3, 4/3, 0)`,
with trace `8/3 > 2`, and for `J ≠ 0` the weights are `J²/12 < 2J²/16` and `J²/6 < 3J²/16`. For all
bases of the two dimers the Gram matrix of the total spin has trace at most `3`, and both weights
are at least `J²/16`. -/
theorem theorem_3_iii :
    dftBasis ∈ unitaryGroup (Config (Fin 2)) ℂ ∧
    ∑ a, ∑ a', gram dftBasis a a' = diagonal ![4 / 3, 4 / 3, 0] ∧
    trace (∑ a, ∑ a', gram dftBasis a a') = 8 / 3 ∧
    (∀ J : ℝ, J ≠ 0 → 1 / 16 * frobeniusSq (flipPart (fanTwo J) dftBasis 1) = 1 / 12 * J ^ 2 ∧
      1 / 12 * J ^ 2 < 2 / 16 * J ^ 2 ∧
      1 / 16 * frobeniusSq (flipPart (fanThree J) dftBasis 1) = 1 / 6 * J ^ 2 ∧
      1 / 6 * J ^ 2 < 3 / 16 * J ^ 2) ∧
    (∀ UA ∈ unitaryGroup (Config (Fin 2)) ℂ, trace (∑ a, ∑ a', gram UA a a') ≤ 3) ∧
    ∀ J : ℝ, ∀ UA ∈ unitaryGroup (Config (Fin 2)) ℂ, ∀ UB ∈ unitaryGroup (Config (Fin 2)) ℂ,
      1 / 16 * J ^ 2 ≤ 1 / 16 * frobeniusSq (flipPart (fanTwo J) UA UB) ∧
      1 / 16 * J ^ 2 ≤ 1 / 16 * frobeniusSq (flipPart (fanThree J) UA UB) := by
  have hd : (2 : ℝ) ^ Fintype.card (Fin 2) * 2 ^ Fintype.card (Fin 2) = 16 := by norm_num
  have hsum : ∑ a, ∑ a', gram dftBasis a a' = diagonal ![4 / 3, 4 / 3, 0] := by
    simp only [dft_gram, Fin.sum_univ_two]
    ext μ ν
    fin_cases μ <;> fin_cases ν <;> simp <;> norm_num
  have htr : ∀ U : Op (Fin 2), trace (∑ a, ∑ a', gram U a a')
      = ∑ a, ∑ a', trace (gram U a a') := fun U => by simp only [trace_sum]
  have ht : ∀ a a', trace (gram dftBasis a a') = 2 / 3 := fun a a' => by
    rw [dft_gram, trace_diagonal]
    simp [Fin.sum_univ_three]
    norm_num
  have hzero : ∀ a b α β, bloch dftBasis a α ⬝ᵥ bloch (1 : Op (Fin 2)) b β = 0 := by
    intro a b α β
    have h2 : bloch dftBasis a α 2 = 0 := by
      obtain ⟨h1, h2, h3, h4⟩ := dft_bloch a
      have hα : α = ![0, 0] ∨ α = ![0, 1] ∨ α = ![1, 0] ∨ α = ![1, 1] := by
        revert α
        decide
      rcases hα with rfl | rfl | rfl | rfl
      · rw [h1]
        rfl
      · rw [h2]
        rfl
      · rw [h3]
        rfl
      · rw [h4]
        rfl
    rw [one_bloch]
    simp [dotProduct, Fin.sum_univ_three, h2]
  refine ⟨dftBasis_unitary, hsum, ?_, fun J hJ => ⟨?_, ?_, ?_, ?_⟩, fun UA hUA => ?_,
    fun J UA hA UB hB => ⟨?_, ?_⟩⟩
  · rw [hsum, trace_diagonal]
    simp [Fin.sum_univ_three]
    norm_num
  · have h := frobeniusSq_expand (fanTwo J) dftBasis_unitary (one_mem_unitary (B := Fin 2))
    rw [hd] at h
    rw [h]
    simp only [hzero, ht, trace_gram_one, fanTwo, Fin.sum_univ_two]
    simp
    ring
  · nlinarith [sq_pos_of_ne_zero hJ]
  · have h := frobeniusSq_expand (fanThree J) dftBasis_unitary (one_mem_unitary (B := Fin 2))
    rw [hd] at h
    rw [h]
    simp only [hzero, ht, trace_gram_one, fanThree, Fin.sum_univ_two]
    simp
    ring
  · nlinarith [sq_pos_of_ne_zero hJ]
  · rw [htr]
    exact trace_gram_pair_le hUA
  · have h := frobeniusSq_expand (fanTwo J) hA hB
    rw [hd] at h
    rw [h]
    have hq : 0 ≤ 1 / 16 * ∑ α, ∑ β, (∑ a, ∑ b, fanTwo J a b *
        (bloch UA a α ⬝ᵥ bloch UB b β)) ^ 2 := by positivity
    have k1 := trace_gram_pair_le hA
    have k2 := trace_gram_le hB 0
    have e1 : ∑ a, ∑ b, fanTwo J a b ^ 2 = 2 * J ^ 2 := by
      simp [fanTwo, Fin.sum_univ_two]
    have e2 : ∑ a, ∑ b, ∑ b', fanTwo J a b * fanTwo J a b' * trace (gram UB b b')
        = 2 * J ^ 2 * trace (gram UB 0 0) := by
      simp [fanTwo, Fin.sum_univ_two]
      ring
    have e3 : ∑ b, ∑ a, ∑ a', fanTwo J a b * fanTwo J a' b * trace (gram UA a a')
        = J ^ 2 * ∑ a, ∑ a', trace (gram UA a a') := by
      simp [fanTwo, Fin.sum_univ_two]
      ring
    rw [e1, e2, e3]
    nlinarith [mul_le_mul_of_nonneg_left k1 (sq_nonneg J), mul_le_mul_of_nonneg_left k2
      (sq_nonneg J)]
  · have h := frobeniusSq_expand (fanThree J) hA hB
    rw [hd] at h
    rw [h]
    have hq : 0 ≤ 1 / 16 * ∑ α, ∑ β, (∑ a, ∑ b, fanThree J a b *
        (bloch UA a α ⬝ᵥ bloch UB b β)) ^ 2 := by positivity
    have k1 := trace_gram_pair_le hA
    have k2 := trace_gram_pair_le hB
    have k3 := trace_gram_le hB 0
    have k4 := trace_gram_le hA 1
    have e1 : ∑ a, ∑ b, fanThree J a b ^ 2 = 3 * J ^ 2 := by
      simp [fanThree, Fin.sum_univ_two]
      ring
    have e2 : ∑ a, ∑ b, ∑ b', fanThree J a b * fanThree J a b' * trace (gram UB b b')
        = J ^ 2 * trace (gram UB 0 0) + J ^ 2 * ∑ b, ∑ b', trace (gram UB b b') := by
      simp [fanThree, Fin.sum_univ_two]
      ring
    have e3 : ∑ b, ∑ a, ∑ a', fanThree J a b * fanThree J a' b * trace (gram UA a a')
        = J ^ 2 * ∑ a, ∑ a', trace (gram UA a a') + J ^ 2 * trace (gram UA 1 1) := by
      simp [fanThree, Fin.sum_univ_two]
      ring
    rw [e1, e2, e3]
    nlinarith [mul_le_mul_of_nonneg_left k1 (sq_nonneg J), mul_le_mul_of_nonneg_left k2
      (sq_nonneg J), mul_le_mul_of_nonneg_left k3 (sq_nonneg J), mul_le_mul_of_nonneg_left k4
      (sq_nonneg J)]

end SignFloor
