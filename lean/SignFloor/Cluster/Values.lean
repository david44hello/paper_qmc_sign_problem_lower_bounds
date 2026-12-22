/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SignFloor.Cluster.Exact
public import SignFloor.Cluster.Fourier

/-!
# The trace norm of one bond in special cluster bases
-/

@[expose] public section

open Matrix
open scoped Kronecker ComplexOrder

namespace SignFloor

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

section ControlledValue

theorem flipOne_apply_self (a : A) (s : Config A) : flipOne a s a = s a + 1 :=
  Function.update_self _ _ _

theorem flipOne_apply_ne {a k : A} (hk : k ≠ a) (s : Config A) : flipOne a s k = s k :=
  Function.update_of_ne hk _ _

theorem offDiag_controlled {a : A} {u : Config A → specialUnitaryGroup (Fin 2) ℂ}
    (hu : IsControl a u) (κ : Fin 3) (s t : Config A) :
    offDiag (rotatedPauli (controlled a u) a κ) s t
      = if t = flipOne a s then ((u s).1ᴴ * pauli κ * (u s).1) (s a) (s a + 1) else 0 := by
  have hflip : ∀ x y : Fin 2, x ≠ y → y = x + 1 := by decide
  unfold offDiag rotatedPauli
  rw [rotated_controlled hu]
  by_cases h : t = flipOne a s
  · subst h
    have h1 : ∀ k, k ≠ a → s k = flipOne a s k := fun k hk => (flipOne_apply_ne hk s).symm
    have h2 : s ≠ flipOne a s := fun h => by
      have h3 := congrFun h a
      rw [flipOne_apply_self] at h3
      exact fin_two_add_one_ne _ h3
    rw [ite_eq_right h2, ite_eq_left h1, ite_eq_left rfl, flipOne_apply_self, hu s _ h1]
  · rw [ite_eq_right h]
    split_ifs with h1 h2
    · rfl
    · refine absurd (funext fun k => ?_) h
      by_cases hk : k = a
      · subst hk
        rw [flipOne_apply_self]
        refine hflip _ _ fun h3 => h1 (funext fun j => ?_)
        by_cases hj : j = k
        · rw [hj, h3]
        · exact h2 j hj
      · rw [flipOne_apply_ne hk, h2 k hk]
    · rfl

theorem rotated_twoSpin_heisenberg (J : ℝ) (u v : specialUnitaryGroup (Fin 2) ℂ)
    (p q : Fin 2 × Fin 2) : rotated (u.1 ⊗ₖ v.1) (twoSpin (J • 1)) p q
      = ∑ κ, ((1 / 4 * J : ℝ) : ℂ) *
        ((u.1ᴴ * pauli κ * u.1) p.1 q.1 * (v.1ᴴ * pauli κ * v.1) p.2 q.2) := by
  have h1 : twoSpin (J • 1) = ∑ κ, ((1 / 4 * J : ℝ) : ℂ) • (pauli κ ⊗ₖ pauli κ) := by
    unfold twoSpin
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [Finset.sum_eq_single κ (fun ν _ h => by simp [Matrix.one_apply_ne h.symm]) (by simp),
      smul_smul]
    congr 1
    simp
  rw [h1, rotated_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [rotated_smul, Matrix.smul_apply]
  unfold rotated
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul]
  rfl

/-- For controlled `SU(2)` bases on both clusters the normalized trace norm is `|J| / 4`. -/
theorem traceNorm_controlled {a : A} {b : B} {u : Config A → specialUnitaryGroup (Fin 2) ℂ}
    {v : Config B → specialUnitaryGroup (Fin 2) ℂ} (hu : IsControl a u) (hv : IsControl b v)
    (J : ℝ) : 1 / (2 ^ Fintype.card A * 2 ^ Fintype.card B)
      * traceNorm (flipPart (singleBond a b J) (controlled a u) (controlled b v)) = 1 / 4 *
          |J| := by
  let π : Equiv.Perm (Config A × Config B) := Equiv.prodCongr (flipOne a) (flipOne b)
  have hent : ∀ p q, flipPart (singleBond a b J) (controlled a u) (controlled b v) p q
      = if q = π p then rotated ((u p.1).1 ⊗ₖ (v p.2).1) (twoSpin (J • 1)) (p.1 a, p.2 b)
          (p.1 a + 1, p.2 b + 1) else 0 := by
    intro p q
    rw [flipPart_single, Matrix.sum_apply, rotated_twoSpin_heisenberg]
    simp only [Matrix.smul_apply, kroneckerMap_apply, offDiag_controlled hu,
      offDiag_controlled hv, smul_eq_mul]
    have hq : q = π p ↔ q.1 = flipOne a p.1 ∧ q.2 = flipOne b p.2 := Prod.ext_iff
    by_cases h1 : q.1 = flipOne a p.1 <;> by_cases h2 : q.2 = flipOne b p.2 <;>
      simp [hq, h1, h2]
  rw [traceNorm_monomial _ π fun p q h => by rw [hent, ite_eq_right h]]
  let F : Config A → Config B → ℝ := fun s s' =>
    ‖rotated ((u s).1 ⊗ₖ (v s').1) (twoSpin (J • 1)) (s a, s' b) (s a + 1, s' b + 1)‖
  have hE : entryNorm (flipPart (singleBond a b J) (controlled a u) (controlled b v))
      = ∑ s, ∑ s', F s s' := by
    unfold entryNorm
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
    rw [Finset.sum_eq_single (π (s, s')) (fun q _ h => by rw [hent, ite_eq_right h, norm_zero])
      (by simp), hent, ite_eq_left rfl]
  have hpair : ∀ s s', F s s' + F s (flipOne b s') = |J| / 2 := by
    intro s s'
    have hvv : v (flipOne b s') = v s' := (hv s' _ fun k hk => (flipOne_apply_ne hk s').symm).symm
    have h1 := (theorem_1_iii_heisenberg J (u s) (v s')).2
    simp only [F, hvv, flipOne_apply_self]
    rw [rotated_twoSpin, twoSpin_equal, twoSpin_opposite] at h1
    rw [rotated_twoSpin, twoSpin_flip_norm, twoSpin_flip_norm, ← h1]
    generalize s a = x
    generalize s' b = y
    fin_cases x <;> fin_cases y <;> simp [add_comm]
  have hsum : ∀ s, ∑ s', F s s' = 2 ^ Fintype.card B * (|J| / 4) := by
    intro s
    have h1 := Equiv.sum_comp (flipOne b) (F s)
    have h2 : ∑ s' : Config B, (F s s' + F s (flipOne b s')) = 2 ^ Fintype.card B * (|J| / 2) := by
      rw [Finset.sum_congr rfl fun s' _ => hpair s s']
      simp
    rw [Finset.sum_add_distrib, h1] at h2
    linarith
  rw [hE, Finset.sum_congr rfl fun s _ => hsum s]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : ((Fintype.card (Config A) : ℕ) : ℝ) = 2 ^ Fintype.card A := by simp
  rw [hc]
  field_simp

end ControlledValue

section ZeroGram

theorem bloch_eq_zero_of_gram {U : Op A} {a : A} (h : gram U a a = 0) (α : Config A) :
    bloch U a α = 0 := by
  have k1 := trace_gram U a a
  rw [h, trace_zero] at k1
  have k2 : ∑ α, ∑ μ, bloch U a α μ * bloch U a α μ = 0 := by
    rcases mul_eq_zero.1 k1.symm with h | h
    · exact absurd h (by positivity)
    · exact h
  have k3 := (Finset.sum_eq_zero_iff_of_nonneg fun α _ =>
    Finset.sum_nonneg fun μ _ => mul_self_nonneg (bloch U a α μ)).1 k2 α (Finset.mem_univ α)
  have k4 := (Finset.sum_eq_zero_iff_of_nonneg fun μ _ =>
    mul_self_nonneg (bloch U a α μ)).1 k3
  funext μ
  exact mul_self_eq_zero.1 (k4 μ (Finset.mem_univ μ))

theorem offDiag_eq_self {U : Op A} {a : A} (h : gram U a a = 0) (μ : Fin 3) :
    offDiag (rotatedPauli U a μ) = rotatedPauli U a μ := by
  ext p q
  unfold offDiag
  split_ifs with hpq
  · subst hpq
    rw [rotatedPauli_diag, bloch_eq_zero_of_gram h]
    simp
  · rfl

theorem trace_rotatedPauli {U : Op A} (hU : U ∈ unitaryGroup (Config A) ℂ) (a : A) (μ : Fin 3) :
    trace (rotatedPauli U a μ) = 0 := by
  unfold rotatedPauli rotated
  rw [trace_mul_comm, ← mul_assoc, show U * Uᴴ = 1 from mem_unitaryGroup_iff.1 hU, one_mul,
    trace_onSite_pauli]

theorem unitary_smul_sign {m : Type*} [Fintype m] [DecidableEq m] {W : Matrix m m ℂ}
    (hW : W ∈ unitaryGroup m ℂ) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    (ε : ℂ) • W ∈ unitaryGroup m ℂ := by
  have h := mem_unitaryGroup_iff.1 hW
  rw [mem_unitaryGroup_iff, star_smul, smul_mul_smul_comm, h]
  rcases hε with rfl | rfl <;> simp

/-- If the diagonal Gram blocks of both sites vanish, the normalized trace norm is `3 |J| / 8`. -/
theorem traceNorm_zero_gram {UA : Op A} {UB : Op B} (hA : UA ∈ unitaryGroup (Config A) ℂ)
    (hB : UB ∈ unitaryGroup (Config B) ℂ) {a : A} {b : B} (ha : gram UA a a = 0)
    (hb : gram UB b b = 0) (J : ℝ) : 1 / (2 ^ Fintype.card A * 2 ^ Fintype.card B)
      * traceNorm (flipPart (singleBond a b J) UA UB) = 3 / 8 * |J| := by
  obtain ⟨hS1, hS2⟩ := swapWitness_involution hA hB a b
  have hSe := swapWitness_eq hA hB a b
  have hW1 : pauliWitness UA UB a b 1 = ∑ μ, rotatedPauli UA a μ ⊗ₖ rotatedPauli UB b μ := by
    unfold pauliWitness
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_eq_single μ (fun ν _ h => by rw [Matrix.one_apply_ne h.symm]; simp) (by simp)]
    simp
  have htrS : trace (swapWitness UA UB a b)
      = ((2 ^ Fintype.card A * 2 ^ Fintype.card B / 2 : ℝ) : ℂ) := by
    rw [hSe, hW1, trace_add, trace_smul, trace_smul, trace_sum]
    simp only [trace_kronecker, trace_rotatedPauli hA, zero_mul, Finset.sum_const_zero, smul_zero,
      zero_add, trace_one, Fintype.card_prod]
    simp
    ring
  have hX : flipPart (singleBond a b J) UA UB = ((1 / 4 * J : ℝ) : ℂ) • pauliWitness UA UB a b
      1 := by
    rw [flipPart_single, hW1, Finset.smul_sum]
    simp only [offDiag_eq_self ha, offDiag_eq_self hb]
  set S := swapWitness UA UB a b with hS
  obtain ⟨ε, hε, hεJ⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ J = ε * |J| := by
    rcases le_total 0 J with h | h
    · exact ⟨1, Or.inl rfl, by rw [abs_of_nonneg h, one_mul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [abs_of_nonpos h]; ring⟩
  let T : Matrix (Config A × Config B) (Config A × Config B) ℂ :=
    ((|J| / 4 : ℝ) : ℂ) • 1 + ((|J| / 8 : ℝ) : ℂ) • ((1 - S)ᴴ * (1 - S))
  have hsq : (1 - S)ᴴ * (1 - S) = (2 : ℂ) • 1 - (2 : ℂ) • S := by
    rw [conjTranspose_sub, conjTranspose_one, hS1.eq]
    simp only [sub_mul, mul_sub, one_mul, mul_one, hS2]
    module
  have hT : T.PosSemidef := by
    refine PosSemidef.add (PosSemidef.one.smul ?_)
      ((posSemidef_conjTranspose_mul_self _).smul ?_)
    · rw [← Complex.ofReal_zero, Complex.real_le_real]
      positivity
    · rw [← Complex.ofReal_zero, Complex.real_le_real]
      positivity
  have hXT : flipPart (singleBond a b J) UA UB = ((ε : ℂ) • S) * T := by
    have h1 : pauliWitness UA UB a b 1 = (2 : ℂ) • S - 1 := by
      rw [hSe]
      push_cast
      module
    rw [hX, h1]
    simp only [T, hsq]
    simp only [mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one, hS2]
    have h2 : (J : ℂ) = (ε : ℂ) * ((|J| : ℝ) : ℂ) := by exact_mod_cast hεJ
    push_cast
    rw [h2]
    module
  rw [traceNorm_polar (unitary_smul_sign (involution_unitary hS1 hS2) hε) hT hXT]
  have h3 : trace T = ((3 / 8 * |J| * (2 ^ Fintype.card A * 2 ^ Fintype.card B) : ℝ) : ℂ) := by
    simp only [T, hsq, trace_add, trace_sub, trace_smul, htrS, trace_one, Fintype.card_prod]
    simp
    ring
  rw [h3, Complex.ofReal_re]
  field_simp

end ZeroGram

section Polynomial

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- If the squares of the singular values can only be `0`, `p²` and `q²`, the trace norm is a
combination of the traces of `Xᴴ X` and its square. -/
theorem traceNorm_of_cubic (X : Matrix m m ℂ) {p q α β : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : Xᴴ * X * (Xᴴ * X - ((p ^ 2 : ℝ) : ℂ) • 1) * (Xᴴ * X - ((q ^ 2 : ℝ) : ℂ) • 1) = 0)
    (h1 : α * p ^ 2 + β * p ^ 4 = p) (h2 : α * q ^ 2 + β * q ^ 4 = q) :
    traceNorm X = α * (trace (Xᴴ * X)).re + β * (trace (Xᴴ * X * (Xᴴ * X))).re := by
  set hH := isHermitian_conjTranspose_mul_self X with hHdef
  have hpos : (Xᴴ * X).PosSemidef := posSemidef_conjTranspose_mul_self X
  obtain ⟨V, hV, hZ⟩ := exists_ofEigen hH
  set μ := hH.eigenvalues with hμ
  have hVV : Vᴴ * V = 1 := mem_unitaryGroup_iff'.1 hV
  have hmul : ∀ d e : m → ℝ, ofEigen V d * ofEigen V e = ofEigen V fun i => d i * e i := by
    intro d e
    unfold ofEigen
    calc V * diagonal (fun i => (d i : ℂ)) * Vᴴ * (V * diagonal (fun i => (e i : ℂ)) * Vᴴ)
        = V * (diagonal (fun i => (d i : ℂ)) * (Vᴴ * V) * diagonal fun i => (e i : ℂ)) * Vᴴ := by
          simp only [mul_assoc]
      _ = _ := by
          rw [hVV, mul_one, diagonal_mul_diagonal]
          push_cast
          rfl
  have hsub : ∀ (d : m → ℝ) (c : ℝ), ofEigen V d - (c : ℂ) • 1 = ofEigen V fun i => d i - c := by
    intro d c
    have h3 : ((c : ℂ) • (1 : Matrix m m ℂ)) = V * diagonal (fun _ => (c : ℂ)) * Vᴴ := by
      have h4 : diagonal (fun _ : m => (c : ℂ)) = (c : ℂ) • (1 : Matrix m m ℂ) := by
        ext i j
        by_cases hij : i = j <;> simp [hij]
      rw [h4, mul_smul_comm, mul_one, smul_mul_assoc, show V * Vᴴ = 1 from mem_unitaryGroup_iff.1
          hV]
    unfold ofEigen
    rw [h3, ← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
    push_cast
    rfl
  have hroot : ∀ i, μ i * (μ i - p ^ 2) * (μ i - q ^ 2) = 0 := by
    intro i
    have h3 : ofEigen V (fun i => μ i * (μ i - p ^ 2) * (μ i - q ^ 2)) = 0 := by
      rw [← h]
      conv_rhs => rw [hZ]
      rw [hsub, hsub, hmul, hmul]
    have h4 : diagonal (fun i => ((μ i * (μ i - p ^ 2) * (μ i - q ^ 2) : ℝ) : ℂ)) = 0 := by
      have h5 := congrArg (fun M => Vᴴ * M * V) h3
      simp only [ofEigen, mul_zero, zero_mul] at h5
      rw [← h5]
      calc _ = (Vᴴ * V) * diagonal (fun i =>
            ((μ i * (μ i - p ^ 2) * (μ i - q ^ 2) : ℝ) : ℂ)) * (Vᴴ * V) := by
            rw [hVV, one_mul, mul_one]
        _ = _ := by simp only [mul_assoc]
    have h6 := congrFun (congrFun h4 i) i
    rw [diagonal_apply_eq, Matrix.zero_apply] at h6
    exact_mod_cast h6
  have hsqrt : ∀ i, √(μ i) = α * μ i + β * (μ i * μ i) := by
    intro i
    rcases mul_eq_zero.1 (hroot i) with h3 | h3
    · rcases mul_eq_zero.1 h3 with h4 | h4
      · rw [h4]
        simp
      · rw [sub_eq_zero.1 h4, Real.sqrt_sq hp]
        linear_combination -h1
    · rw [sub_eq_zero.1 h3, Real.sqrt_sq hq]
      linear_combination -h2
  have t1 : trace (Xᴴ * X) = ((∑ i, μ i : ℝ) : ℂ) := by
    conv_lhs => rw [hZ]
    exact trace_ofEigen hV _
  have t2 : trace (Xᴴ * X * (Xᴴ * X)) = ((∑ i, μ i * μ i : ℝ) : ℂ) := by
    conv_lhs => rw [hZ, hmul]
    exact trace_ofEigen hV _
  rw [t1, t2, Complex.ofReal_re, Complex.ofReal_re, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => hsqrt i

end Polynomial

end SignFloor
