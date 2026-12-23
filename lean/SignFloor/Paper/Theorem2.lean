/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SignFloor.Trial
public import SignFloor.Paper.Lemma1

/-!
# Theorem 2: floors at zero and positive temperature and in the thermodynamic limit
-/

@[expose] public section

open Matrix Filter

namespace SignFloor

section General

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem minEigenvalue_eq_sInf [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) (j : n) :
    minEigenvalue H ≤ hH.eigenvalues j := by
  obtain ⟨i, hi, h⟩ := exists_ground hH
  rw [hi]
  exact h j

/-- The free energy lies above the ground energy minus the entropy of the uniform state. -/
theorem freeEnergy_ge [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) {N : ℕ} (hN : 0 < N)
    (hn : Fintype.card n = 2 ^ N) {β : ℝ} (hβ : 0 < β) :
    minEigenvalue H / N - Real.log 2 / β ≤ freeEnergy N β H := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  unfold freeEnergy
  rw [← Complex.ofReal_neg, trace_exp_smul hH, Complex.ofReal_re, le_div_iff₀ (by positivity)]
  have h1 : ∑ i, Real.exp (-β * hH.eigenvalues i) ≤ 2 ^ N * Real.exp (-β * minEigenvalue H) := by
    have h2 : ∀ i ∈ Finset.univ, Real.exp (-β * hH.eigenvalues i)
        ≤ Real.exp (-β * minEigenvalue H) := fun i _ =>
      Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left (minEigenvalue_eq_sInf hH i) (by linarith))
    refine (Finset.sum_le_card_nsmul _ _ _ h2).trans (le_of_eq ?_)
    rw [Finset.card_univ, hn, nsmul_eq_mul]
    push_cast
    rfl
  have h3 := Real.log_le_log (Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty) h1
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_pow] at h3
  have h4 : (minEigenvalue H / N - Real.log 2 / β) * (β * N)
      = β * minEigenvalue H - N * Real.log 2 := by field_simp
  rw [h4]
  linarith

/-- The free energy lies below the ground energy. -/
theorem freeEnergy_le [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) {N : ℕ} (hN : 0 < N)
    {β : ℝ} (hβ : 0 < β) : freeEnergy N β H ≤ minEigenvalue H / N := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  obtain ⟨i, hi, -⟩ := exists_ground hH
  unfold freeEnergy
  rw [← Complex.ofReal_neg, trace_exp_smul hH, Complex.ofReal_re, div_le_iff₀ (by positivity)]
  have h1 : Real.exp (-β * minEigenvalue H) ≤ ∑ i, Real.exp (-β * hH.eigenvalues i) := by
    rw [hi]
    exact Finset.single_le_sum (f := fun i => Real.exp (-β * hH.eigenvalues i))
      (fun i _ => (Real.exp_pos _).le) (Finset.mem_univ i)
  have h2 := Real.log_le_log (Real.exp_pos _) h1
  rw [Real.log_exp] at h2
  have h3 : minEigenvalue H / N * (β * N) = β * minEigenvalue H := by field_simp
  rw [h3]
  linarith

/-- Superadditivity of the least eigenvalue. -/
theorem sum_minEigenvalue_le [Nonempty n] {ι : Type*} (s : Finset ι) (A : ι → Matrix n n ℂ)
    (hA : ∀ k ∈ s, (A k).IsHermitian) :
    ∑ k ∈ s, minEigenvalue (A k) ≤ minEigenvalue (∑ k ∈ s, A k) := by
  have hS : (∑ k ∈ s, A k).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_sum]
    exact Finset.sum_congr rfl hA
  obtain ⟨φ, h1, h2⟩ := exists_ground_vector hS
  rw [← h2, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have h3 := minEigenvalue_le (hA k hk) φ
  rwa [h1, mul_one] at h3

end General

section Finite

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem card_config : Fintype.card (Config V) = 2 ^ Fintype.card V := by simp

theorem groundCost_ge (M : SpinModel V) (u : V → specialUnitaryGroup (Fin 2) ℂ) :
    minEigenvalue M.hamiltonian / Fintype.card V + 1 / 4 * M.bondSum
      ≤ groundCost (Fintype.card V) M.hamiltonian (siteRotation u) := by
  have h1 := minEigenvalue_comparison_rotated_le M u
  have h2 := div_le_div_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) (Fintype.card V))
  unfold groundCost SpinModel.bondSum
  rw [mul_div_assoc] at h2
  linarith

theorem cost_ge [Nonempty V] (M : SpinModel V) (u : V → specialUnitaryGroup (Fin 2) ℂ) {β : ℝ}
    (hβ : 0 < β) :
    groundCost (Fintype.card V) M.hamiltonian (siteRotation u) - Real.log 2 / β
      ≤ cost (Fintype.card V) β M.hamiltonian (siteRotation u) := by
  have h1 := freeEnergy_ge (hamiltonian_isHermitian M) Fintype.card_pos card_config hβ
  have h2 := freeEnergy_le (comparison_isHermitian (rotated_isHermitian (siteRotation u)
    (hamiltonian_isHermitian M))) (Fintype.card_pos (α := V)) hβ
  unfold groundCost cost
  linarith

theorem groundCost_bddBelow (M : SpinModel V) : BddBelow (Set.range fun u =>
    groundCost (Fintype.card V) M.hamiltonian (siteRotation u)) :=
  ⟨0, by
    rintro _ ⟨u, rfl⟩
    exact (lemma_1_i_general (hamiltonian_isHermitian M) (siteRotation_unitary u) _).2.2.1⟩

theorem optimalCost_ge [Nonempty V] (M : SpinModel V) {β : ℝ} (hβ : 0 < β) :
    max 0 (optimalGroundCost M.hamiltonian - Real.log 2 / β) ≤ optimalCost β M.hamiltonian := by
  refine le_ciInf fun u => max_le ?_ ?_
  · exact ((lemma_1_i_general (hamiltonian_isHermitian M) (siteRotation_unitary u) _).2.2.2 β hβ).2
  · have h := ciInf_le (groundCost_bddBelow M) u
    have h2 := cost_ge M u hβ
    unfold optimalGroundCost
    linarith

/-- The inequalities of Theorem 2 (i) without the condition that there is a site. Outside the domain
of the physical quantities this is only an
algebraic statement. -/
theorem theorem_2_i_general (M : SpinModel V) :
    (∀ u : V → specialUnitaryGroup (Fin 2) ℂ,
      minEigenvalue (comparison (rotated (siteRotation u) M.hamiltonian)) / Fintype.card V
        ≤ -(1 / 4) * M.bondSum) ∧
    max 0 (minEigenvalue M.hamiltonian / Fintype.card V + 1 / 4 * M.bondSum)
      ≤ optimalGroundCost M.hamiltonian := by
  refine ⟨fun u => ?_, le_ciInf fun u => max_le ?_ (groundCost_ge M u)⟩
  · have h := div_le_div_of_nonneg_right (minEigenvalue_comparison_rotated_le M u)
      (Nat.cast_nonneg (α := ℝ) (Fintype.card V))
    rwa [mul_div_assoc] at h
  · exact (lemma_1_i_general (hamiltonian_isHermitian M) (siteRotation_unitary u) _).2.2.1

/-- **Theorem 2 (i).** At temperature zero the comparison ground energy per site is at most
`-σ̄(H) / 4` for every single-site rotation, so the least cost is at least
`max (0, e₀(H) + σ̄(H) / 4)`. There is at least one site. -/
theorem theorem_2_i [Nonempty V] (M : SpinModel V) :
    (∀ u : V → specialUnitaryGroup (Fin 2) ℂ,
      minEigenvalue (comparison (rotated (siteRotation u) M.hamiltonian)) / Fintype.card V
        ≤ -(1 / 4) * M.bondSum) ∧
    max 0 (minEigenvalue M.hamiltonian / Fintype.card V + 1 / 4 * M.bondSum)
      ≤ optimalGroundCost M.hamiltonian :=
  theorem_2_i_general M

/-- **Theorem 2 (ii), one finite system.** The ceiling at positive temperature from the product
states `⨂ᵢ ½ (1 + p σˣ)`, where `Real.binEntropy` is the binary entropy `h₂` in natural units, the
two universal bounds on free energies, and the resulting bounds on the cost of every rotation and on
the least cost. -/
theorem theorem_2_ii [Nonempty V] (M : SpinModel V) {β : ℝ} (hβ : 0 < β) :
    (∀ u : V → specialUnitaryGroup (Fin 2) ℂ,
      freeEnergy (Fintype.card V) β (comparison (rotated (siteRotation u) M.hamiltonian))
        ≤ ⨅ p : Set.Icc (0 : ℝ) 1,
          (-(p.1 ^ 2 / 4) * M.bondSum - 1 / β * Real.binEntropy ((1 + p.1) / 2))) ∧
    minEigenvalue M.hamiltonian / Fintype.card V - Real.log 2 / β
      ≤ freeEnergy (Fintype.card V) β M.hamiltonian ∧
    (∀ u : V → specialUnitaryGroup (Fin 2) ℂ,
      freeEnergy (Fintype.card V) β (comparison (rotated (siteRotation u) M.hamiltonian))
        ≤ minEigenvalue (comparison (rotated (siteRotation u) M.hamiltonian)) / Fintype.card V) ∧
    (∀ u : V → specialUnitaryGroup (Fin 2) ℂ,
      groundCost (Fintype.card V) M.hamiltonian (siteRotation u) - Real.log 2 / β
        ≤ cost (Fintype.card V) β M.hamiltonian (siteRotation u)) ∧
    max 0 (minEigenvalue M.hamiltonian / Fintype.card V + 1 / 4 * M.bondSum - Real.log 2 / β)
      ≤ optimalCost β M.hamiltonian := by
  have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, by simp⟩⟩
  refine ⟨fun u => le_ciInf fun p => freeEnergy_ceiling M u hβ p.2.1 p.2.2,
    freeEnergy_ge (hamiltonian_isHermitian M) Fintype.card_pos card_config hβ,
    fun u => freeEnergy_le (comparison_isHermitian (rotated_isHermitian _
      (hamiltonian_isHermitian M))) (Fintype.card_pos (α := V)) hβ,
    fun u => cost_ge M u hβ, ?_⟩
  refine le_trans (max_le_max le_rfl ?_) (optimalCost_ge M hβ)
  have h := (le_max_right _ _).trans (theorem_2_i M).2
  linarith

end Finite

section Limit

variable {V : ℕ → Type*} [∀ k, Fintype (V k)] [∀ k, DecidableEq (V k)] [∀ k, Nonempty (V k)]

/-- **Theorem 2 (ii), thermodynamic limit.** For every sequence of spin models the lower limit of
the least cost at inverse temperature `β` is at least `max (0, c - ln 2 / β)`, where `c` is the
lower limit of the least cost at temperature zero. It is positive as soon as `ln 2 / β < c`. The
limits are taken in the extended real numbers. -/
theorem theorem_2_ii_limit (M : ∀ k, SpinModel (V k)) :
    let c := liminf (fun k => (optimalGroundCost (M k).hamiltonian : EReal)) atTop
    ∀ β : ℝ, 0 < β →
      max 0 (c - (Real.log 2 / β : ℝ))
        ≤ liminf (fun k => (optimalCost β (M k).hamiltonian : EReal)) atTop ∧
      ((Real.log 2 / β : ℝ) < c →
        0 < liminf (fun k => (optimalCost β (M k).hamiltonian : EReal)) atTop) := by
  intro c β hβ
  have h1 : max 0 (c - (Real.log 2 / β : ℝ))
      ≤ liminf (fun k => (optimalCost β (M k).hamiltonian : EReal)) atTop := by
    refine max_le ?_ ?_
    · refine le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall fun k => ?_)
      exact_mod_cast (le_max_left _ _).trans (optimalCost_ge (M k) hβ)
    · have h2 : ∀ k, (optimalGroundCost (M k).hamiltonian : EReal)
          + ((-(Real.log 2 / β) : ℝ) : EReal) ≤ (optimalCost β (M k).hamiltonian : EReal) := by
        intro k
        have h3 := (le_max_right _ _).trans (optimalCost_ge (M k) hβ)
        rw [← EReal.coe_add]
        exact_mod_cast (by linarith : optimalGroundCost (M k).hamiltonian + -(Real.log 2 / β)
          ≤ optimalCost β (M k).hamiltonian)
      calc c - (Real.log 2 / β : ℝ)
          = c + liminf (fun _ : ℕ => ((-(Real.log 2 / β) : ℝ) : EReal)) atTop := by
            rw [liminf_const, EReal.coe_neg, sub_eq_add_neg]
        _ ≤ liminf ((fun k => (optimalGroundCost (M k).hamiltonian : EReal))
              + fun _ => ((-(Real.log 2 / β) : ℝ) : EReal)) atTop := EReal.le_liminf_add
        _ ≤ _ := liminf_le_liminf (Eventually.of_forall h2)
  refine ⟨h1, fun h => lt_of_lt_of_le ?_ h1⟩
  exact lt_max_of_lt_right (EReal.sub_pos.2 h)

/-- **Theorem 2 (iii).** Anderson's bound. Let every Hamiltonian of the sequence be a sum of
Hermitian cluster terms whose least eigenvalues add up to at least `e` per site, up to an error
`δ k → 0`, and let the bond sums be at least `s`, up to the same error. Then the lower limits of the
least costs at temperature zero and at inverse temperature `β` are at least `e + s / 4` and
`e + s / 4 - ln 2 / β`. If `δ k = 0` for every `k`, the first bound holds for each system. -/
theorem theorem_2_iii (M : ∀ k, SpinModel (V k)) {ι : ℕ → Type*} (A : ∀ k, Finset (ι k))
    (h : ∀ k, ι k → Op (V k)) (e s : ℝ) (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (nhds 0))
    (hherm : ∀ k, ∀ a ∈ A k, (h k a).IsHermitian)
    (hcover : ∀ k, (M k).hamiltonian = ∑ a ∈ A k, h k a)
    (he : ∀ k, e - δ k ≤ (∑ a ∈ A k, minEigenvalue (h k a)) / Fintype.card (V k))
    (hs : ∀ k, s - δ k ≤ (M k).bondSum) :
    (∀ k, e - δ k ≤ minEigenvalue (M k).hamiltonian / Fintype.card (V k)) ∧
    ((∀ k, δ k = 0) →
      ((e + 1 / 4 * s : ℝ) : EReal) ≤ ⨅ k, (optimalGroundCost (M k).hamiltonian : EReal) ∧
      ⨅ k, (optimalGroundCost (M k).hamiltonian : EReal)
        ≤ liminf (fun k => (optimalGroundCost (M k).hamiltonian : EReal)) atTop) ∧
    ((e + 1 / 4 * s : ℝ) : EReal)
      ≤ liminf (fun k => (optimalGroundCost (M k).hamiltonian : EReal)) atTop ∧
    ∀ β : ℝ, 0 < β →
      ((max 0 (e + 1 / 4 * s - Real.log 2 / β) : ℝ) : EReal)
        ≤ liminf (fun k => (optimalCost β (M k).hamiltonian : EReal)) atTop ∧
      (0 < e + 1 / 4 * s → Real.log 2 / (e + 1 / 4 * s) < β →
        0 < liminf (fun k => (optimalCost β (M k).hamiltonian : EReal)) atTop) := by
  have h1 : ∀ k, e - δ k ≤ minEigenvalue (M k).hamiltonian / Fintype.card (V k) := by
    intro k
    refine (he k).trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
    rw [hcover k]
    exact sum_minEigenvalue_le (A k) (h k) (hherm k)
  have h2 : ∀ k, e + 1 / 4 * s - 5 / 4 * δ k ≤ optimalGroundCost (M k).hamiltonian := by
    intro k
    have h3 := (le_max_right _ _).trans (theorem_2_i (M k)).2
    linarith [h1 k, hs k]
  have h3 : ((e + 1 / 4 * s : ℝ) : EReal)
      ≤ liminf (fun k => (optimalGroundCost (M k).hamiltonian : EReal)) atTop := by
    have h4 : Tendsto (fun k => ((e + 1 / 4 * s - 5 / 4 * δ k : ℝ) : EReal)) atTop
        (nhds ((e + 1 / 4 * s : ℝ) : EReal)) := by
      refine (continuous_coe_real_ereal.tendsto _).comp ?_
      simpa using (hδ.const_mul (5 / 4)).const_sub (e + 1 / 4 * s)
    rw [← h4.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun k => by exact_mod_cast h2 k)
  refine ⟨h1, fun h0 => ⟨le_iInf fun k => ?_, ?_⟩, h3, fun β hβ => ?_⟩
  · have h4 := h2 k
    rw [h0 k, mul_zero, sub_zero] at h4
    exact_mod_cast h4
  · exact le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall fun k => iInf_le _ k)
  · obtain ⟨h4, h5⟩ := theorem_2_ii_limit M β hβ
    constructor
    · refine le_trans ?_ h4
      rw [EReal.coe_strictMono.monotone.map_max, EReal.coe_zero]
      refine max_le_max le_rfl ?_
      rw [EReal.coe_sub]
      exact EReal.sub_le_sub h3 le_rfl
    · intro hc hb
      refine h5 (lt_of_lt_of_le ?_ h3)
      have : Real.log 2 / β < e + 1 / 4 * s := by
        rw [div_lt_iff₀ hβ]
        rw [div_lt_iff₀ hc] at hb
        linarith
      exact_mod_cast this

end Limit

end SignFloor
