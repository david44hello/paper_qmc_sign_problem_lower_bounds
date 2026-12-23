/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SignFloor.Fock.Chain
public import SignFloor.Fock.Monomial

/-!
# Theorem 4: orbital rotations of the Hubbard model
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace SignFloor

variable {M : ℕ}

/-- The rotated interaction: for unitary `u` and `v` some unitary operator `G` on the Fock space
carries out the substitution `c_{i↑} = ∑ u_{ip} c_{p↑}`, `c_{i↓} = ∑ v_{ip} c_{p↓}`, and turns the
Hubbard Hamiltonian into the one with the interaction tensor `V_{pq;rs}`. It keeps the particle
numbers of both spin directions. So for Hermitian `T` and `β > 0` the free energy of every sector
with at most `M` particles of each spin direction is unchanged. -/
theorem theorem_4_rotation (T : Matrix (Fin M) (Fin M) ℂ) (U : ℝ) {u v : Matrix (Fin M) (Fin M) ℂ}
    (hu : u ∈ unitaryGroup (Fin M) ℂ) (hv : v ∈ unitaryGroup (Fin M) ℂ) :
    (∃ G ∈ unitaryGroup (Config (Mode M)) ℂ,
      (∀ i, rotated G (annihilate (up i)) = ∑ p, u i p • annihilate (up p))
        ∧ (∀ i, rotated G (annihilate (down i)) = ∑ p, v i p • annihilate (down p))
        ∧ rotated G (hubbard T U) = orbitalHubbard T U u v
        ∧ ∀ a b s t, G s t ≠ 0 → (InSector a b s ↔ InSector a b t))
      ∧ ∀ (a b : ℕ) (β : ℝ), T.IsHermitian → 1 ≤ M → a ≤ M → b ≤ M → 0 < β →
        freeEnergy M β (restrict (InSector a b) (orbitalHubbard T U u v))
          = freeEnergy M β (restrict (InSector a b) (hubbard T U)) := by
  obtain ⟨G, h⟩ := exists_implementsOrbitals hu hv
  exact ⟨⟨G, h.unitary, h.up_eq, h.down_eq, h.rotated_hubbard T U, h.sector hu hv⟩,
    fun a b β _ _ _ _ _ => freeEnergy_orbitalHubbard hu hv T U a b β⟩

/-- The range of the participation ratio: it lies between `1 / M` and `1`, it is `1` exactly for a
site permutation times phases, and it is `1 / M` exactly if all moduli are equal. -/
theorem theorem_4_participation (hM : 1 ≤ M) {u : Matrix (Fin M) (Fin M) ℂ}
    (hu : u ∈ unitaryGroup (Fin M) ℂ) :
    1 / M ≤ participation u ∧ participation u ≤ 1 ∧ (participation u = 1 ↔ IsMonomial u)
      ∧ (participation u = 1 / M ↔ ∀ i p, ‖u i p‖ ^ 2 = 1 / M) :=
  ⟨le_participation hu hM, participation_le_one hu, participation_eq_one_iff hu hM,
    participation_eq_inv_iff hu hM⟩

set_option linter.unusedVariables false in -- the conditions name the domain, the proof does not need all of them
/-- **Theorem 4 (i).** The exact identity for the weight of the entries of the interaction tensor
that change both pairs of orbitals, for `M ≥ 1`. -/
theorem theorem_4_i (hM : 1 ≤ M) (U : ℝ) {u v : Matrix (Fin M) (Fin M) ℂ}
    (hu : u ∈ unitaryGroup (Fin M) ℂ) (hv : v ∈ unitaryGroup (Fin M) ℂ) :
    twoFlipWeight U u v
      = U ^ 2 * M * (1 - participation u - participation v) + diagonalWeight U u v :=
  twoFlipWeight_eq hu hv U

/-- **Theorem 4 (ii).** The weight of all off-diagonal entries of the interaction tensor, its lower
bound, and the case in which it vanishes. -/
theorem theorem_4_ii (hM : 1 ≤ M) (U : ℝ) {u v : Matrix (Fin M) (Fin M) ℂ}
    (hu : u ∈ unitaryGroup (Fin M) ℂ) (hv : v ∈ unitaryGroup (Fin M) ℂ) :
    diagonalWeight U u v ≤ U ^ 2 * M * min (participation u) (participation v)
      ∧ offDiagonalWeight U u v = U ^ 2 * M - diagonalWeight U u v
      ∧ U ^ 2 * M * (1 - min (participation u) (participation v)) ≤ offDiagonalWeight U u v
      ∧ (U ≠ 0 → (offDiagonalWeight U u v = 0 ↔ min (participation u) (participation v) = 1))
      ∧ (min (participation u) (participation v) = 1 ↔ IsMonomial u ∧ IsMonomial v) := by
  have h1 := diagonalWeight_le hu hv U
  have h2 := offDiagonalWeight_eq hu hv U
  have h3 : U ^ 2 * M * (1 - min (participation u) (participation v))
      ≤ offDiagonalWeight U u v := by
    rw [h2, mul_sub, mul_one]
    linarith
  have h4 : min (participation u) (participation v) = 1 ↔ IsMonomial u ∧ IsMonomial v := by
    rw [← participation_eq_one_iff hu hM, ← participation_eq_one_iff hv hM]
    constructor
    · intro h
      exact ⟨le_antisymm (participation_le_one hu) (h ▸ min_le_left _ _),
        le_antisymm (participation_le_one hv) (h ▸ min_le_right _ _)⟩
    · rintro ⟨h5, h6⟩
      rw [h5, h6, min_self]
  refine ⟨h1, h2, h3, fun hU => ⟨fun h => ?_, fun h => ?_⟩, h4⟩
  · rw [h] at h3
    have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM
    have h5 : 1 - min (participation u) (participation v) ≤ 0 := by
      by_contra h6
      push Not at h6
      have : 0 < U ^ 2 * M * (1 - min (participation u) (participation v)) := by positivity
      linarith
    have h6 := (min_le_left (participation u) (participation v)).trans (participation_le_one hu)
    linarith
  · obtain ⟨h5, h6⟩ := h4.1 h
    exact offDiagonalWeight_of_monomial h5 h6 U

theorem optimalOrbitalCost_eq_zero {T u v : Matrix (Fin M) (Fin M) ℂ} (hT : T.IsHermitian)
    {U : ℝ} {a b : ℕ} {β : ℝ} (hβ : 0 ≤ β) (hu : u ∈ unitaryGroup (Fin M) ℂ)
    (hv : v ∈ unitaryGroup (Fin M) ℂ) (h : orbitalCost T U a b β u v = 0) :
    optimalOrbitalCost T U a b β = 0 := by
  have h1 : ∀ w : unitaryGroup (Fin M) ℂ × unitaryGroup (Fin M) ℂ,
      0 ≤ orbitalCost T U a b β w.1.1 w.2.1 := fun w =>
    orbitalCost_nonneg hT U a b hβ w.1.2 w.2.2
  have h2 : BddBelow (Set.range fun w : unitaryGroup (Fin M) ℂ × unitaryGroup (Fin M) ℂ =>
      orbitalCost T U a b β w.1.1 w.2.1) := ⟨0, by
    rintro x ⟨w, rfl⟩
    exact h1 w⟩
  have h3 := ciInf_le h2 (⟨u, hu⟩, ⟨v, hv⟩)
  exact le_antisymm (h3.trans_eq h) (le_ciInf h1)

/-- **Theorem 4 (iii).** On an open chain with Hermitian hopping between nearest neighbours some
phases of the sites make all hopping amplitudes nonpositive. In this localized basis the interaction
tensor is diagonal and the Hamiltonian is stoquastic, for every `U`. The cost of every pair of
unitary orbitals is nonnegative, so the least sign cost is zero in every sector with at most `M`
particles of each spin direction and at every temperature. The site energies `T i i` are arbitrary real numbers. -/
theorem theorem_4_iii (hM : 1 ≤ M) {T : Matrix (Fin M) (Fin M) ℂ} (hT : T.IsHermitian)
    (hpath : ∀ i j, T i j ≠ 0 → (i : ℕ) ≤ j + 1 ∧ (j : ℕ) ≤ i + 1) :
    ∃ θ : Fin M → ℂ, (∀ i, ‖θ i‖ = 1)
      ∧ (∀ i j, i ≠ j → ((diagonal θ)ᴴ * T * diagonal θ) i j = -(‖T i j‖ : ℂ))
      ∧ participation (diagonal θ) = 1
      ∧ ∀ U : ℝ, offDiagonalWeight U (diagonal θ) (diagonal θ) = 0
        ∧ (∀ s t, s ≠ t → orbitalHubbard T U (diagonal θ) (diagonal θ) s t ≤ 0)
        ∧ ∀ (a b : ℕ) (β : ℝ), a ≤ M → b ≤ M → 0 < β →
          orbitalCost T U a b β (diagonal θ) (diagonal θ) = 0
            ∧ (∀ u ∈ unitaryGroup (Fin M) ℂ, ∀ v ∈ unitaryGroup (Fin M) ℂ,
              0 ≤ orbitalCost T U a b β u v)
            ∧ optimalOrbitalCost T U a b β = 0 := by
  obtain ⟨θ, h1, h2⟩ := exists_site_phases hT hpath
  have hu := diagonal_unitary h1
  have hm := diagonal_isMonomial h1
  refine ⟨θ, h1, h2, hm.participation_eq hM, fun U => ?_⟩
  have h3 : ∀ s t, s ≠ t → orbitalHubbard T U (diagonal θ) (diagonal θ) s t ≤ 0 := by
    have h4 : ∀ i j, i ≠ j → ((diagonal θ)ᴴ * T * diagonal θ) i j ≤ 0 := fun i j hij => by
      rw [h2 i j hij, neg_nonpos, Complex.zero_le_real]
      exact norm_nonneg _
    have h5 : ∀ i j, ((diagonal θ)ᴴ * T * diagonal θ) i j ≠ 0
        → (i : ℕ) ≤ j + 1 ∧ (j : ℕ) ≤ i + 1 := fun i j hij => hpath i j fun h => hij (by
      rw [phase_conj_apply, h, mul_zero, zero_mul])
    exact fun s t hst => orbitalHubbard_nonpos U h4 h4 h5 h5 hm hm hst
  refine ⟨offDiagonalWeight_of_monomial hm hm U, h3, fun a b β _ _ hβ => ?_⟩
  have h4 : orbitalCost T U a b β (diagonal θ) (diagonal θ) = 0 := by
    have h5 : comparison (restrict (InSector a b) (orbitalHubbard T U (diagonal θ) (diagonal θ)))
        = restrict (InSector a b) (orbitalHubbard T U (diagonal θ) (diagonal θ)) :=
      comparison_eq_self fun s t hst => h3 s.1 t.1 fun h => hst (Subtype.ext h)
    unfold orbitalCost
    rw [h5, freeEnergy_orbitalHubbard hu hu, sub_self]
  exact ⟨h4, fun u hu v hv => orbitalCost_nonneg hT U a b hβ.le hu hv,
    optimalOrbitalCost_eq_zero hT hβ.le hu hu h4⟩

set_option linter.unusedVariables false in -- the conditions name the domain, the proof does not need all of them
/-- **Theorem 4 (iv).** Let `M ≥ 1` and `β > 0`, and take a sector with at most `M` particles of each
spin direction. The cost does not change if the orbitals are permuted and get other phases. If the cost of the localized basis is positive in a sector, then there is a `δ > 0` such that the
cost stays positive while `1 - min (IPR u) (IPR v) < δ`, and on the complement the interaction
tensor has off-diagonal weight at least `δ U² M`. The weight of the entries that change both pairs
is at least `δ U² M` if `IPR u + IPR v ≤ 1 - δ`. -/
theorem theorem_4_iv (hM : 1 ≤ M) {T : Matrix (Fin M) (Fin M) ℂ} (hT : T.IsHermitian) (U : ℝ)
    {a b : ℕ} (ha : a ≤ M) (hb : b ≤ M) {β : ℝ} (hβ : 0 < β) :
    (∀ u ∈ unitaryGroup (Fin M) ℂ, ∀ v ∈ unitaryGroup (Fin M) ℂ,
      ∀ m ∈ unitaryGroup (Fin M) ℂ, ∀ m' ∈ unitaryGroup (Fin M) ℂ, IsMonomial m → IsMonomial m' →
        orbitalCost T U a b β (u * m) (v * m') = orbitalCost T U a b β u v)
      ∧ (0 < orbitalCost T U a b β 1 1 → ∃ δ : ℝ, 0 < δ
        ∧ (∀ u ∈ unitaryGroup (Fin M) ℂ, ∀ v ∈ unitaryGroup (Fin M) ℂ,
          1 - min (participation u) (participation v) < δ → 0 < orbitalCost T U a b β u v)
        ∧ (∀ u ∈ unitaryGroup (Fin M) ℂ, ∀ v ∈ unitaryGroup (Fin M) ℂ,
          δ ≤ 1 - min (participation u) (participation v) →
            δ * U ^ 2 * M ≤ offDiagonalWeight U u v)
        ∧ (∀ u ∈ unitaryGroup (Fin M) ℂ, ∀ v ∈ unitaryGroup (Fin M) ℂ,
          participation u + participation v ≤ 1 - δ → δ * U ^ 2 * M ≤ twoFlipWeight U u v)) := by
  refine ⟨fun u hu v hv m hm m' hm' h h' =>
    orbitalCost_mul_monomial hu hv hm hm' h h' T U a b β, fun h0 => ?_⟩
  have key : ∃ δ : ℝ, 0 < δ ∧ ∀ w : unitaryGroup (Fin M) ℂ × unitaryGroup (Fin M) ℂ,
      1 - min (participation w.1.1) (participation w.2.1) < δ →
        0 < orbitalCost T U a b β w.1.1 w.2.1 := by
    have hcost := continuous_orbitalCost hT U a b β
    have hg : Continuous fun w : unitaryGroup (Fin M) ℂ × unitaryGroup (Fin M) ℂ =>
        1 - min (participation w.1.1) (participation w.2.1) :=
      continuous_const.sub
        ((continuous_participation.comp (continuous_subtype_val.comp continuous_fst)).min
          (continuous_participation.comp (continuous_subtype_val.comp continuous_snd)))
    have hK : IsCompact {w : unitaryGroup (Fin M) ℂ × unitaryGroup (Fin M) ℂ |
        orbitalCost T U a b β w.1.1 w.2.1 ≤ 0} := (isClosed_le hcost continuous_const).isCompact
    rcases Set.eq_empty_or_nonempty {w : unitaryGroup (Fin M) ℂ × unitaryGroup (Fin M) ℂ |
        orbitalCost T U a b β w.1.1 w.2.1 ≤ 0} with h1 | h1
    · refine ⟨1, one_pos, fun w _ => ?_⟩
      by_contra h2
      exact (h1 ▸ (not_lt.1 h2 : w ∈ {w : unitaryGroup (Fin M) ℂ × unitaryGroup (Fin M) ℂ |
        orbitalCost T U a b β w.1.1 w.2.1 ≤ 0}) : w ∈ (∅ : Set _))
    · obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn h1 hg.continuousOn
      refine ⟨1 - min (participation x.1.1) (participation x.2.1), ?_, fun w hw => ?_⟩
      · have h2 := (min_le_left (participation x.1.1) (participation x.2.1)).trans
          (participation_le_one x.1.2)
        refine lt_of_le_of_ne (by linarith) fun h3 => ?_
        obtain ⟨h4, h5⟩ := (theorem_4_ii hM U x.1.2 x.2.2).2.2.2.2.1 (by linarith)
        have h6 := orbitalCost_mul_monomial (one_mem _) (one_mem _) x.1.2 x.2.2 h4 h5 T U a b β
        rw [Matrix.one_mul, Matrix.one_mul] at h6
        have h7 : orbitalCost T U a b β x.1.1 x.2.1 ≤ 0 := hx
        rw [h6] at h7
        linarith
      · by_contra h2
        exact absurd (hmin (not_lt.1 h2)) (not_le.2 hw)
  obtain ⟨δ, hδ, h1⟩ := key
  refine ⟨δ, hδ, fun u hu v hv h => h1 (⟨u, hu⟩, ⟨v, hv⟩) h, fun u hu v hv h => ?_,
    fun u hu v hv h => ?_⟩
  · have h2 := (theorem_4_ii hM U hu hv).2.2.1
    have h3 : U ^ 2 * M * δ ≤ U ^ 2 * M * (1 - min (participation u) (participation v)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    linarith
  · have h2 := theorem_4_i hM U hu hv
    have h3 : U ^ 2 * M * δ ≤ U ^ 2 * M * (1 - participation u - participation v) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h4 : 0 ≤ diagonalWeight U u v :=
      Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun r _ => sq_nonneg _
    linarith

end SignFloor
