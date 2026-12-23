/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SignFloor.Fock.Participation
public import SignFloor.Fock.Restrict

/-!
# The Hubbard Hamiltonian in rotated orbitals
-/

@[expose] public section

open Matrix

namespace SignFloor

variable {M : ℕ}

/-- The least comparison cost over all orbital rotations. -/
noncomputable def optimalOrbitalCost (T : Matrix (Fin M) (Fin M) ℂ) (U : ℝ) (a b : ℕ) (β : ℝ) : ℝ :=
  ⨅ w : unitaryGroup (Fin M) ℂ × unitaryGroup (Fin M) ℂ, orbitalCost T U a b β w.1.1 w.2.1

section Quadratic

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

theorem sum_smul_mul_sum_smul {α γ : Type*} [Fintype α] [Fintype γ] {n : Type*} [Fintype n]
    (a : α → ℂ) (b : γ → ℂ) (X : α → Matrix n n ℂ) (Y : γ → Matrix n n ℂ) :
    (∑ x, a x • X x) * ∑ y, b y • Y y = ∑ x, ∑ y, (a x * b y) • (X x * Y y) := by
  rw [Finset.sum_mul_sum]
  simp only [smul_mul_smul_comm]

theorem sum_comm_pairs {α γ δ ε E : Type*} [Fintype α] [Fintype γ] [Fintype δ] [Fintype ε]
    [AddCommMonoid E] (f : α → γ → δ → ε → E) :
    ∑ i, ∑ j, ∑ p, ∑ q, f i j p q = ∑ p, ∑ q, ∑ i, ∑ j, f i j p q := by
  have h := Finset.sum_comm (s := (Finset.univ : Finset (α × γ)))
    (t := (Finset.univ : Finset (δ × ε))) (f := fun x y => f x.1 x.2 y.1 y.2)
  simpa only [Fintype.sum_prod_type] using h

/-- A unitary operator that implements the orbital rotation `W` maps the second quantization of `A`
to the one of `W† A W`. -/
theorem rotated_quadratic {W : Matrix ι ι ℂ} {G : Op ι} (hG : G ∈ unitaryGroup (Config ι) ℂ)
    (h : ∀ i, Gᴴ * annihilate i * G = ∑ p, W i p • annihilate p) (A : Matrix ι ι ℂ) :
    rotated G (quadratic A) = quadratic (Wᴴ * A * W) := by
  have h1 : ∀ i, rotated G (annihilate i) = ∑ p, W i p • annihilate p := h
  have h2 : ∀ i, rotated G (create i) = ∑ p, star (W i p) • create p := fun i => by
    have h3 := congrArg conjTranspose (h1 i)
    unfold rotated at h3 ⊢
    unfold create
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc]
      at h3
    rw [h3, conjTranspose_sum]
    simp only [conjTranspose_smul]
  unfold quadratic
  simp only [rotated_sum, rotated_smul, rotated_mul hG, h1, h2, sum_smul_mul_sum_smul,
    Finset.smul_sum, smul_smul]
  rw [sum_comm_pairs]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  simp only [← Finset.sum_smul]
  congr 1
  rw [Matrix.mul_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [conjTranspose_apply]
  ring

theorem quadratic_spinBlock (A B : Matrix (Fin M) (Fin M) ℂ) :
    quadratic (spinBlock A B) = ∑ p, ∑ q, (A p q • (create (up p) * annihilate (up q))
      + B p q • (create (down p) * annihilate (down q))) := by
  unfold quadratic
  rw [sum_mode]
  simp only [sum_mode (M := M), spinBlock_up_up, spinBlock_up_down, spinBlock_down_up,
    spinBlock_down_down, zero_smul, Finset.sum_const_zero, add_zero, zero_add,
    Finset.sum_add_distrib]

theorem number_up_eq (i : Fin M) :
    number (up i) = quadratic (spinBlock (Matrix.single i i (1 : ℂ)) 0) := by
  rw [quadratic_spinBlock]
  unfold number
  rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
  · simp
  · intro q _ hq
    simp [hq.symm]
  · simp
  · intro p _ hp
    refine Finset.sum_eq_zero fun q _ => ?_
    simp [hp.symm]
  · simp

theorem number_down_eq (i : Fin M) :
    number (down i) = quadratic (spinBlock 0 (Matrix.single i i (1 : ℂ))) := by
  rw [quadratic_spinBlock]
  unfold number
  rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
  · simp
  · intro q _ hq
    simp [hq.symm]
  · simp
  · intro p _ hp
    refine Finset.sum_eq_zero fun q _ => ?_
    simp [hp.symm]
  · simp

theorem spinBlock_conjTranspose (A B : Matrix (Fin M) (Fin M) ℂ) :
    (spinBlock A B)ᴴ = spinBlock Aᴴ Bᴴ := by
  apply spinBlock_ext <;> intro i j <;> simp [conjTranspose_apply]

theorem spinBlock_unitary {u v : Matrix (Fin M) (Fin M) ℂ} (hu : u ∈ unitaryGroup (Fin M) ℂ)
    (hv : v ∈ unitaryGroup (Fin M) ℂ) : spinBlock u v ∈ unitaryGroup (Mode M) ℂ := by
  rw [mem_unitaryGroup_iff]
  change spinBlock u v * (spinBlock u v)ᴴ = 1
  rw [spinBlock_conjTranspose, spinBlock_mul, show u * uᴴ = 1 from mem_unitaryGroup_iff.1 hu,
    show v * vᴴ = 1 from mem_unitaryGroup_iff.1 hv, spinBlock_one]

theorem conj_single (u : Matrix (Fin M) (Fin M) ℂ) (i p q : Fin M) :
    (uᴴ * Matrix.single i i (1 : ℂ) * u) p q = star (u i p) * u i q := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj.symm]
    · simp
  · intro j _ hj
    rw [Matrix.mul_apply, Finset.sum_eq_zero, zero_mul]
    intro k _
    simp [hj.symm]
  · simp

end Quadratic

section Orbital

variable {u v : Matrix (Fin M) (Fin M) ℂ} {G : Op (Mode M)}

/-- An operator that implements the rotation of the orbitals by `u` and `v`. -/
structure ImplementsOrbitals (u v : Matrix (Fin M) (Fin M) ℂ) (G : Op (Mode M)) : Prop where
  unitary : G ∈ unitaryGroup (Config (Mode M)) ℂ
  up_eq : ∀ i, Gᴴ * annihilate (up i) * G = ∑ p, u i p • annihilate (up p)
  down_eq : ∀ i, Gᴴ * annihilate (down i) * G = ∑ p, v i p • annihilate (down p)

theorem exists_implementsOrbitals (hu : u ∈ unitaryGroup (Fin M) ℂ)
    (hv : v ∈ unitaryGroup (Fin M) ℂ) : ∃ G, ImplementsOrbitals u v G := by
  obtain ⟨G, hG, h, -⟩ := exists_second_quantization (spinBlock_unitary hu hv)
  refine ⟨G, hG, fun i => ?_, fun i => ?_⟩
  · rw [h, sum_mode]
    simp
  · rw [h, sum_mode]
    simp

theorem ImplementsOrbitals.rotated_quadratic (h : ImplementsOrbitals u v G)
    (A B : Matrix (Fin M) (Fin M) ℂ) : rotated G (quadratic (spinBlock A B))
      = quadratic (spinBlock (uᴴ * A * u) (vᴴ * B * v)) := by
  have h1 : ∀ i, Gᴴ * annihilate i * G = ∑ p, spinBlock u v i p • annihilate p := fun i => by
    rcases mode_cases i with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [h.up_eq, sum_mode]
      simp
    · rw [h.down_eq, sum_mode]
      simp
  rw [SignFloor.rotated_quadratic h.unitary h1, spinBlock_conjTranspose, spinBlock_mul,
    spinBlock_mul]

theorem ImplementsOrbitals.rotated_number_up (h : ImplementsOrbitals u v G) (i : Fin M) :
    rotated G (number (up i)) = ∑ x : Fin M × Fin M,
      (star (u i x.1) * u i x.2) • (create (up x.1) * annihilate (up x.2)) := by
  rw [number_up_eq, h.rotated_quadratic, quadratic_spinBlock, Fintype.sum_prod_type]
  simp only [conj_single, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply, zero_smul, add_zero]

theorem ImplementsOrbitals.rotated_number_down (h : ImplementsOrbitals u v G) (i : Fin M) :
    rotated G (number (down i)) = ∑ x : Fin M × Fin M,
      (star (v i x.1) * v i x.2) • (create (down x.1) * annihilate (down x.2)) := by
  rw [number_down_eq, h.rotated_quadratic, quadratic_spinBlock, Fintype.sum_prod_type]
  simp only [conj_single, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply, zero_smul, zero_add]

/-- The Hamiltonian in the rotated orbitals is unitarily equivalent to the original one. -/
theorem ImplementsOrbitals.rotated_hubbard (h : ImplementsOrbitals u v G)
    (T : Matrix (Fin M) (Fin M) ℂ) (U : ℝ) :
    rotated G (hubbard T U) = orbitalHubbard T U u v := by
  unfold hubbard orbitalHubbard
  rw [rotated_add, hopping_eq, h.rotated_quadratic, quadratic_spinBlock, rotated_smul, rotated_sum]
  congr 1
  simp only [rotated_mul h.unitary, h.rotated_number_up, h.rotated_number_down,
    sum_smul_mul_sum_smul]
  rw [Finset.sum_comm]
  have h1 : ∀ x : Fin M × Fin M, ∑ i, ∑ y : Fin M × Fin M,
      (star (u i x.1) * u i x.2 * (star (v i y.1) * v i y.2))
        • (create (up x.1) * annihilate (up x.2) * (create (down y.1) * annihilate (down y.2)))
      = ∑ y : Fin M × Fin M, (∑ i, star (u i x.1) * u i x.2 * (star (v i y.1) * v i y.2))
        • (create (up x.1) * annihilate (up x.2)
          * (create (down y.1) * annihilate (down y.2))) := fun x => by
    rw [Finset.sum_comm]
    simp only [Finset.sum_smul]
  simp only [h1]
  simp only [Finset.smul_sum, smul_smul]
  simp only [Fintype.sum_prod_type]
  rfl

theorem diagonal_mul_eq {n : Type*} [Fintype n] [DecidableEq n] {f g : n → ℂ} {G : Matrix n n ℂ}
    (hG : G ∈ unitaryGroup n ℂ) (h : rotated G (diagonal f) = diagonal g) {s t : n}
    (hst : G s t ≠ 0) : f s = g t := by
  have h1 : diagonal f * G = G * diagonal g := by
    rw [← h]
    unfold rotated
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, show G * Gᴴ = 1 from mem_unitaryGroup_iff.1 hG,
      Matrix.one_mul]
  have h2 := congrFun (congrFun h1 s) t
  rw [diagonal_mul, mul_diagonal, mul_comm] at h2
  exact mul_left_cancel₀ hst h2

/-- A rotation of the orbitals keeps the number of particles of each spin direction. -/
theorem ImplementsOrbitals.sector (hu : u ∈ unitaryGroup (Fin M) ℂ)
    (hv : v ∈ unitaryGroup (Fin M) ℂ) (h : ImplementsOrbitals u v G) (a b : ℕ)
    (s t : Config (Mode M)) (hst : G s t ≠ 0) : InSector a b s ↔ InSector a b t := by
  have hu' : uᴴ * u = 1 := mem_unitaryGroup_iff'.1 hu
  have hv' : vᴴ * v = 1 := mem_unitaryGroup_iff'.1 hv
  have e1 : quadratic (spinBlock (1 : Matrix (Fin M) (Fin M) ℂ) 0)
      = diagonal fun s : Config (Mode M) => ((upCount s : ℕ) : ℂ) := by
    rw [← diagonal_one, ← diagonal_zero, spinBlock_diagonal, quadratic_diagonal]
    congr 1
    funext s
    rw [sum_mode]
    simp [upCount]
  have e2 : quadratic (spinBlock 0 (1 : Matrix (Fin M) (Fin M) ℂ))
      = diagonal fun s : Config (Mode M) => ((downCount s : ℕ) : ℂ) := by
    rw [← diagonal_one, ← diagonal_zero, spinBlock_diagonal, quadratic_diagonal]
    congr 1
    funext s
    rw [sum_mode]
    simp [downCount]
  have h1 := h.rotated_quadratic 1 0
  have h2 := h.rotated_quadratic 0 1
  rw [Matrix.mul_one, hu', Matrix.mul_zero, Matrix.zero_mul, e1] at h1
  rw [Matrix.mul_one, hv', Matrix.mul_zero, Matrix.zero_mul, e2] at h2
  have h3 : upCount s = upCount t := by exact_mod_cast diagonal_mul_eq h.unitary h1 hst
  have h4 : downCount s = downCount t := by exact_mod_cast diagonal_mul_eq h.unitary h2 hst
  unfold InSector
  rw [h3, h4]

/-- In every sector the free energy does not depend on the orbitals. -/
theorem freeEnergy_orbitalHubbard (hu : u ∈ unitaryGroup (Fin M) ℂ)
    (hv : v ∈ unitaryGroup (Fin M) ℂ) (T : Matrix (Fin M) (Fin M) ℂ) (U : ℝ) (a b : ℕ) (β : ℝ) :
    freeEnergy M β (restrict (InSector a b) (orbitalHubbard T U u v))
      = freeEnergy M β (restrict (InSector a b) (hubbard T U)) := by
  obtain ⟨G, h⟩ := exists_implementsOrbitals hu hv
  rw [← h.rotated_hubbard T U, restrict_rotated (h.sector hu hv a b),
    freeEnergy_rotated M β (restrict_unitary h.unitary (h.sector hu hv a b))]

theorem hubbard_isHermitian {T : Matrix (Fin M) (Fin M) ℂ} (hT : T.IsHermitian) (U : ℝ) :
    (hubbard T U).IsHermitian := by
  have h1 : (hopping T).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [hopping_eq, quadratic_conjTranspose, spinBlock_conjTranspose, hT.eq]
  have h2 : ((U : ℂ) • ∑ i, number (up i) * number (down i) : Op (Mode M)).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_smul, conjTranspose_sum, Complex.star_def, Complex.conj_ofReal]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [number_eq, number_eq, diagonal_mul_diagonal, diagonal_conjTranspose]
    congr 1
    funext s
    simp
  exact h1.add h2

theorem orbitalHubbard_isHermitian {T : Matrix (Fin M) (Fin M) ℂ} (hT : T.IsHermitian) (U : ℝ)
    (hu : u ∈ unitaryGroup (Fin M) ℂ) (hv : v ∈ unitaryGroup (Fin M) ℂ) :
    (orbitalHubbard T U u v).IsHermitian := by
  obtain ⟨G, h⟩ := exists_implementsOrbitals hu hv
  rw [← h.rotated_hubbard T U]
  exact rotated_isHermitian G (hubbard_isHermitian hT U)

/-- The comparison cost is nonnegative for all orbitals. -/
theorem orbitalCost_nonneg {T : Matrix (Fin M) (Fin M) ℂ} (hT : T.IsHermitian) (U : ℝ) (a b : ℕ)
    {β : ℝ} (hβ : 0 ≤ β) (hu : u ∈ unitaryGroup (Fin M) ℂ) (hv : v ∈ unitaryGroup (Fin M) ℂ) :
    0 ≤ orbitalCost T U a b β u v := by
  unfold orbitalCost
  rw [← freeEnergy_orbitalHubbard hu hv, sub_nonneg]
  exact freeEnergy_comparison_le M (restrict_isHermitian (orbitalHubbard_isHermitian hT U hu hv)) hβ

end Orbital

end SignFloor
