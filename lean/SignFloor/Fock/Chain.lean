/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SignFloor.Fock.Orbital

/-!
# Open chains

On a path graph a diagonal phase makes every hopping matrix element nonpositive, and hops between
neighbours carry no fermion sign.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace SignFloor

section Hops

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- A hop between two neighbouring modes carries no sign. -/
theorem create_mul_annihilate_neighbour {p q : ι} (hpq : p < q) (h : ∀ m, p < m → ¬ m < q) :
    create p * annihilate q
      = tensor fun j => if j = p then lowerᴴ else if j = q then lower else 1 := by
  rw [create_eq]
  unfold annihilate
  rw [tensor_mul]
  congr 1
  funext j
  rcases lt_trichotomy j p with h1 | h1 | h1
  · simp [h1, h1.trans hpq, h1.ne, (h1.trans hpq).ne, pauli_z_sq]
  · subst h1
    simp [hpq, raise_pauli_z]
  · rcases lt_trichotomy j q with h2 | h2 | h2
    · exact absurd h2 (h j h1)
    · subst h2
      simp [h1.not_gt, h1.ne']
    · simp [h1.not_gt, h1.ne', h2.not_gt, h2.ne']

theorem hop_nonneg {p q : ι} (hpq : p < q) (h : ∀ m, p < m → ¬ m < q) (s t : Config ι) :
    0 ≤ (create p * annihilate q) s t := by
  rw [create_mul_annihilate_neighbour hpq h]
  unfold tensor
  refine Finset.prod_nonneg fun j _ => ?_
  generalize s j = x
  generalize t j = y
  beta_reduce
  split_ifs <;> fin_cases x <;> fin_cases y <;> simp [lower]

theorem hop_nonneg' {p q : ι} (hpq : p < q) (h : ∀ m, p < m → ¬ m < q) (s t : Config ι) :
    0 ≤ (create q * annihilate p) s t := by
  have h1 : create q * annihilate p = (create p * annihilate q)ᴴ := by
    unfold create
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
  rw [h1, conjTranspose_apply]
  exact star_nonneg_iff.2 (hop_nonneg hpq h t s)

theorem number_apply_ne (p : ι) {s t : Config ι} (h : s ≠ t) : number p s t = 0 := by
  rw [number_eq, diagonal_apply_ne _ h]

end Hops

section Order

variable {M : ℕ}

theorem up_lt_up {i j : Fin M} : up i < up j ↔ i < j := Sum.Lex.inl_lt_inl_iff

theorem down_lt_down {i j : Fin M} : down i < down j ↔ i < j := Sum.Lex.inr_lt_inr_iff

theorem up_lt_down (i j : Fin M) : up i < down j := Sum.Lex.inl_lt_inr i j

theorem up_neighbour {i j : Fin M} (h : (j : ℕ) = i + 1) (m : Mode M) (h1 : up i < m) :
    ¬ m < up j := by
  rcases mode_cases m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [up_lt_up] at h1 ⊢
    rw [Fin.lt_def] at h1 ⊢
    omega
  · exact (up_lt_down j k).not_gt

theorem down_neighbour {i j : Fin M} (h : (j : ℕ) = i + 1) (m : Mode M) (h1 : down i < m) :
    ¬ m < down j := by
  rcases mode_cases m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact absurd h1 (up_lt_down k i).not_gt
  · rw [down_lt_down] at h1 ⊢
    rw [Fin.lt_def] at h1 ⊢
    omega

/-- The two hops between neighbouring sites have nonnegative matrix elements. -/
theorem site_hop_nonneg {i j : Fin M} (h : (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1)
    (s t : Config (Mode M)) : 0 ≤ (create (up i) * annihilate (up j)) s t
      ∧ 0 ≤ (create (down i) * annihilate (down j)) s t := by
  rcases h with h | h
  · have h1 : i < j := by rw [Fin.lt_def]; omega
    exact ⟨hop_nonneg (up_lt_up.2 h1) (up_neighbour h) s t,
      hop_nonneg (down_lt_down.2 h1) (down_neighbour h) s t⟩
  · have h1 : j < i := by rw [Fin.lt_def]; omega
    exact ⟨hop_nonneg' (up_lt_up.2 h1) (up_neighbour h) s t,
      hop_nonneg' (down_lt_down.2 h1) (down_neighbour h) s t⟩

end Order

section Phases

/-- Phases that make a sequence of complex numbers nonpositive. -/
theorem exists_phases (t : ℕ → ℂ) : ∃ φ : ℕ → ℂ, (∀ k, ‖φ k‖ = 1) ∧
    ∀ k, star (φ k) * t k * φ (k + 1) = -(‖t k‖ : ℂ) := by
  let φ : ℕ → ℂ := fun k => Nat.rec 1 (fun k x => if t k = 0 then x else
    -(star (t k) / ‖t k‖) * x) k
  have h0 : ∀ k, φ (k + 1) = if t k = 0 then φ k else -(star (t k) / ‖t k‖) * φ k := fun k => rfl
  have h1 : ∀ k, ‖φ k‖ = 1 := by
    intro k
    induction k with
    | zero => simp [φ]
    | succ k ih =>
      rw [h0]
      split_ifs with h
      · exact ih
      · have h2 : ‖t k‖ ≠ 0 := norm_ne_zero_iff.2 h
        rw [norm_mul, ih, norm_neg, norm_div, norm_star, Complex.norm_real, norm_norm,
          div_self h2, one_mul]
  refine ⟨φ, h1, fun k => ?_⟩
  rw [h0]
  split_ifs with h
  · simp [h]
  · have h2 : (‖t k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h)
    have h3 : star (φ k) * φ k = 1 := by
      rw [Complex.star_def, Complex.conj_mul', h1]
      simp
    have h4 : t k * star (t k) = (‖t k‖ : ℂ) ^ 2 := by
      rw [Complex.star_def, Complex.mul_conj']
    field_simp
    linear_combination (-(t k * star (t k))) * h3 - h4

variable {M : ℕ}

theorem phase_conj_apply (T : Matrix (Fin M) (Fin M) ℂ) (θ : Fin M → ℂ) (i j : Fin M) :
    ((diagonal θ)ᴴ * T * diagonal θ) i j = star (θ i) * T i j * θ j := by
  rw [diagonal_conjTranspose, mul_diagonal, diagonal_mul, Pi.star_apply]

theorem diagonal_unitary {θ : Fin M → ℂ} (h : ∀ i, ‖θ i‖ = 1) :
    diagonal θ ∈ unitaryGroup (Fin M) ℂ := by
  rw [mem_unitaryGroup_iff']
  change (diagonal θ)ᴴ * diagonal θ = 1
  rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', h]
  simp

theorem diagonal_isMonomial {θ : Fin M → ℂ} (h : ∀ i, ‖θ i‖ = 1) : IsMonomial (diagonal θ) :=
  ⟨1, θ, h, fun i p => by
    rw [diagonal_apply, Equiv.Perm.one_apply]
    simp only [eq_comm]⟩

/-- On a path graph a diagonal phase makes all hopping amplitudes nonpositive. -/
theorem exists_site_phases {T : Matrix (Fin M) (Fin M) ℂ} (hT : T.IsHermitian)
    (hpath : ∀ i j, T i j ≠ 0 → (i : ℕ) ≤ j + 1 ∧ (j : ℕ) ≤ i + 1) :
    ∃ θ : Fin M → ℂ, (∀ i, ‖θ i‖ = 1) ∧
      ∀ i j, i ≠ j → ((diagonal θ)ᴴ * T * diagonal θ) i j = -(‖T i j‖ : ℂ) := by
  obtain ⟨φ, h1, h2⟩ := exists_phases fun k =>
    if h : k + 1 < M then T ⟨k, by omega⟩ ⟨k + 1, h⟩ else 0
  have h3 : ∀ i j : Fin M, (j : ℕ) = i + 1 →
      star (φ i) * T i j * φ j = -(‖T i j‖ : ℂ) := by
    intro i j hij
    have h4 := h2 i
    have h5 : (i : ℕ) + 1 < M := hij ▸ j.2
    have h6 : (⟨(i : ℕ) + 1, h5⟩ : Fin M) = j := Fin.ext hij.symm
    rw [dite_eq_left h5, h6, ← hij] at h4
    exact h4
  refine ⟨fun i => φ i, fun i => h1 i, fun i j hij => ?_⟩
  rw [phase_conj_apply]
  by_cases h0 : T i j = 0
  · simp [h0]
  · obtain ⟨h4, h5⟩ := hpath i j h0
    have h6 : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
    rcases (by omega : (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1) with h7 | h7
    · exact h3 i j h7
    · have h8 := congrArg star (h3 j i h7)
      rw [star_mul', star_mul', star_star, star_neg] at h8
      rw [← hT.apply i j, norm_star]
      simp only [Complex.star_def, Complex.conj_ofReal] at h8 ⊢
      linear_combination h8

end Phases

section Stoquastic

variable {M : ℕ}

theorem eq_neg_norm {z : ℂ} (h : z ≤ 0) : z = -(‖z‖ : ℂ) := by
  have h1 := RCLike.norm_of_nonneg' (neg_nonneg.2 h)
  rw [norm_neg] at h1
  exact (neg_eq_iff_eq_neg.1 h1.symm)

/-- If the hopping amplitudes between different sites are nonpositive and join only neighbours, and
if the interaction tensor is diagonal, then the off-diagonal entries are nonpositive. -/
theorem orbitalHubbard_nonpos {T u v : Matrix (Fin M) (Fin M) ℂ} (U : ℝ)
    (hu : ∀ i j, i ≠ j → (uᴴ * T * u) i j ≤ 0) (hv : ∀ i j, i ≠ j → (vᴴ * T * v) i j ≤ 0)
    (hu' : ∀ i j, (uᴴ * T * u) i j ≠ 0 → (i : ℕ) ≤ j + 1 ∧ (j : ℕ) ≤ i + 1)
    (hv' : ∀ i j, (vᴴ * T * v) i j ≠ 0 → (i : ℕ) ≤ j + 1 ∧ (j : ℕ) ≤ i + 1)
    (h1 : IsMonomial u) (h2 : IsMonomial v) {s t : Config (Mode M)} (hst : s ≠ t) :
    orbitalHubbard T U u v s t ≤ 0 := by
  have h3 : ∀ {A : Matrix (Fin M) (Fin M) ℂ}, (∀ i j, i ≠ j → A i j ≤ 0) →
      (∀ i j, A i j ≠ 0 → (i : ℕ) ≤ j + 1 ∧ (j : ℕ) ≤ i + 1) → ∀ i j,
      A i j * (create (up i) * annihilate (up j)) s t ≤ 0
        ∧ A i j * (create (down i) * annihilate (down j)) s t ≤ 0 := by
    intro A hA hA' i j
    by_cases hij : i = j
    · subst hij
      have h4 := number_apply_ne (up i) hst
      have h5 := number_apply_ne (down i) hst
      unfold number at h4 h5
      rw [h4, h5, mul_zero]
      exact ⟨le_rfl, le_rfl⟩
    · by_cases h0 : A i j = 0
      · rw [h0, zero_mul, zero_mul]
        exact ⟨le_rfl, le_rfl⟩
      · obtain ⟨h4, h5⟩ := hA' i j h0
        have h6 : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
        obtain ⟨h7, h8⟩ := site_hop_nonneg (by omega : (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1) s t
        exact ⟨mul_nonpos_of_nonpos_of_nonneg (hA i j hij) h7,
          mul_nonpos_of_nonpos_of_nonneg (hA i j hij) h8⟩
  unfold orbitalHubbard
  rw [Matrix.add_apply]
  refine add_nonpos ?_ (le_of_eq ?_)
  · simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ =>
      add_nonpos (h3 hu hu' i j).1 (h3 hv hv' i j).2
  · simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ =>
      Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s' _ => ?_
    by_cases h : (p, r) = (q, s')
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      have h4 : create (up p) * annihilate (up p) * (create (down r) * annihilate (down r))
          = number (up p) * number (down r) := rfl
      rw [h4, number_eq, number_eq, diagonal_mul_diagonal, diagonal_apply_ne _ hst, mul_zero]
    · rw [interactionTensor_of_monomial h1 h2 U h, zero_mul]

theorem comparison_eq_self {n : Type*} [DecidableEq n] {A : Matrix n n ℂ}
    (h : ∀ s t, s ≠ t → A s t ≤ 0) : comparison A = A := by
  ext s t
  unfold comparison
  split_ifs with hst
  · rw [hst]
  · exact (eq_neg_norm (h s t hst)).symm

end Stoquastic

end SignFloor
