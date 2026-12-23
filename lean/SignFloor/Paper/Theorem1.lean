/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SignFloor.Obstruct

/-!
# Theorem 1: the two-spin-flip floor under single-site rotations
-/

@[expose] public section

open Matrix
open scoped Kronecker

namespace SignFloor

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem hammingDist_eq_two_iff {i j : V} (hij : i ≠ j) {s t : Config V}
    (h : ∀ k, k ≠ i → k ≠ j → s k = t k) :
    hammingDist s t = 2 ↔ ∀ k, s k ≠ t k ↔ k = i ∨ k = j := by
  classical
  have hsub : Finset.univ.filter (fun k => s k ≠ t k) ⊆ {i, j} := by
    intro k hk
    by_contra hc
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    exact (Finset.mem_filter.1 hk).2 (h k hc.1 hc.2)
  constructor
  · intro h2 k
    have h3 := Finset.eq_of_subset_of_card_le hsub
      (by rw [Finset.card_pair hij]; exact h2.ge)
    have h4 : k ∈ Finset.univ.filter (fun k => s k ≠ t k) ↔ k ∈ ({i, j} : Finset V) := by rw [h3]
    simpa using h4
  · intro h2
    have h3 : Finset.univ.filter (fun k => s k ≠ t k) = {i, j} := by
      ext k
      simp [h2 k]
    unfold hammingDist
    rw [h3, Finset.card_pair hij]

omit [DecidableEq V] in
theorem hammingDist_of_mem {e : V × V} (he : e.1 ≠ e.2) {p : Config V × Config V}
    (hp : p ∈ pairSupport e) : hammingDist p.1 p.2 = 2 := by
  refine (hammingDist_eq_two_iff he fun k h1 h2 => ?_).2 hp
  by_contra hc
  rcases (hp k).1 hc with h | h
  · exact h1 h
  · exact h2 h

/-- **Theorem 1 (i).** The pair flips of distinct edges sit at disjoint sets of matrix entries, all
at Hamming distance two. A rotated bond term has no other entry at Hamming distance two, and the
rotated field term has none at all. -/
theorem theorem_1_i (M : SpinModel V) (u : V → specialUnitaryGroup (Fin 2) ℂ) :
    (∀ e ∈ M.edges, ∀ f ∈ M.edges, e ≠ f → Disjoint (pairSupport e) (pairSupport f)) ∧
    (∀ e ∈ M.edges, ∀ p ∈ pairSupport e, hammingDist p.1 p.2 = 2) ∧
    (∀ e ∈ M.edges, ∀ s t : Config V, hammingDist s t = 2 →
      rotated (siteRotation u) (bond e.1 e.2 (M.J e)) s t ≠ 0 → (s, t) ∈ pairSupport e) ∧
    (∀ s t : Config V, hammingDist s t = 2 → rotated (siteRotation u) (zeeman M.B) s t = 0) := by
  refine ⟨fun e he f hf hef => ?_, fun e he p hp => hammingDist_of_mem (M.loopless e he) hp,
    fun e he s t hst h0 => ?_, fun s t hst => ?_⟩
  · rw [Set.disjoint_left]
    intro p hp hq
    apply hef
    apply flipPair_injOn M p.1 he hf
    have key : ∀ g : V × V, p ∈ pairSupport g → flipPair g.1 g.2 p.1 = p.2 := by
      intro g hg
      funext k
      unfold flipPair
      have h2 : ∀ x y : Fin 2, x ≠ y → x + 1 = y := by decide
      split_ifs with hk
      · exact h2 _ _ ((hg k).2 hk)
      · by_contra hc
        exact hk ((hg k).1 hc)
    exact (key e hp).trans (key f hq).symm
  · rw [rotated_bond, bond_apply (M.loopless e he)] at h0
    have h1 : ∀ k, k ≠ e.1 → k ≠ e.2 → s k = t k := by
      by_contra hc
      exact h0 (ite_eq_right hc)
    exact (hammingDist_eq_two_iff (M.loopless e he) h1).1 hst
  · rw [rotated_zeeman]
    unfold zeeman spin
    simp only [Matrix.sum_apply, Matrix.smul_apply, onSite_apply]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun μ _ => ?_
    rw [ite_eq_right]
    · simp
    · intro h
      have h1 : Finset.univ.filter (fun k => s k ≠ t k) ⊆ {i} := by
        intro k hk
        by_contra hc
        exact (Finset.mem_filter.1 hk).2 (h k (by simpa using hc))
      have h2 := Finset.card_le_card h1
      rw [Finset.card_singleton] at h2
      have h3 : (Finset.univ.filter fun k => s k ≠ t k).card = 2 := hst
      omega

theorem twoSpin_apply (J : Matrix (Fin 3) (Fin 3) ℝ) (p q : Fin 2 × Fin 2) :
    twoSpin J p q
      = 1 / 4 * ∑ μ, ∑ ν, (J μ ν : ℂ) * (pauli μ p.1 q.1 * pauli ν p.2 q.2) := by
  unfold twoSpin
  simp [Matrix.sum_apply, kroneckerMap_apply]

/-- A rotation of the two spins turns the coupling tensor `J` into `O₁ᵀ J O₂`. -/
theorem rotated_twoSpin (J : Matrix (Fin 3) (Fin 3) ℝ) (u v : specialUnitaryGroup (Fin 2) ℂ) :
    rotated (u.1 ⊗ₖ v.1) (twoSpin J)
      = twoSpin ((adjointRotation u.1)ᵀ * J * adjointRotation v.1) := by
  have h : ∀ μ ν, rotated (u.1 ⊗ₖ v.1) (pauli μ ⊗ₖ pauli ν)
      = (∑ α, (adjointRotation u.1 μ α : ℂ) • pauli α)
        ⊗ₖ (∑ β, (adjointRotation v.1 ν β : ℂ) • pauli β) := by
    intro μ ν
    unfold rotated
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, conj_pauli, conj_pauli]
  unfold twoSpin
  rw [rotated_smul]
  congr 1
  simp only [rotated_sum, rotated_smul, h]
  ext p q
  simp only [Matrix.sum_apply, Matrix.smul_apply, kroneckerMap_apply, Fin.sum_univ_three,
    Matrix.mul_apply, transpose_apply, Matrix.add_apply, smul_eq_mul]
  push_cast
  ring

theorem twoSpin_equal (M : Matrix (Fin 3) (Fin 3) ℝ) : twoSpin M (0, 0) (1, 1) = flipEqual M := by
  rw [twoSpin_apply]
  simp [pauli, Fin.sum_univ_three, flipEqual, -one_div]
  ring

theorem twoSpin_opposite (M : Matrix (Fin 3) (Fin 3) ℝ) :
    twoSpin M (0, 1) (1, 0) = flipOpposite M := by
  rw [twoSpin_apply]
  simp [pauli, Fin.sum_univ_three, flipOpposite, -one_div]
  ring

theorem norm_sq_flip (M : Matrix (Fin 3) (Fin 3) ℝ) :
    ‖flipEqual M‖ ^ 2 = 1 / 16 * ((M 0 0 - M 1 1) ^ 2 + (M 0 1 + M 1 0) ^ 2) ∧
    ‖flipOpposite M‖ ^ 2 = 1 / 16 * ((M 0 0 + M 1 1) ^ 2 + (M 0 1 - M 1 0) ^ 2) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  constructor
  · simp [flipEqual, Complex.normSq_apply]
    ring
  · simp [flipOpposite, Complex.normSq_apply]
    ring

/-- **Theorem 1 (ii), identities and floor.** Let `u` be a single-site rotation, `O_i` the rotation
of `ℝ³` induced by `u_i`, and `A` the upper left `2 × 2` block of `O_iᵀ J_e O_j` for an edge
`e = (i, j)`. On the pair flips of `e` the entries of the rotated Hamiltonian are those of the
rotated bond term `h` on two spins. The two moduli `|h_{00,11}|` and `|h_{01,10}|` satisfy the
Frobenius and determinant identities, their sum is half the largest singular value of `A`, and this
is at least half the least singular value of `J_e`. -/
theorem theorem_1_ii (M : SpinModel V) (u : V → specialUnitaryGroup (Fin 2) ℂ)
    {e : V × V} (he : e ∈ M.edges) :
    let O := fun i => adjointRotation (u i).1
    let h := rotated ((u e.1).1 ⊗ₖ (u e.2).1) (twoSpin (M.J e))
    let A := block ((O e.1)ᵀ * M.J e * O e.2)
    (∀ i, O i ∈ specialOrthogonalGroup (Fin 3) ℝ ∧
      ∀ μ, (u i).1ᴴ * pauli μ * (u i).1 = ∑ α, (O i μ α : ℂ) • pauli α) ∧
    (∀ s t : Config V, (s, t) ∈ pairSupport e →
      rotated (siteRotation u) M.hamiltonian s t = h (s e.1, s e.2) (t e.1, t e.2)) ∧
    ‖h (0, 0) (1, 1)‖ ^ 2 + ‖h (0, 1) (1, 0)‖ ^ 2 = 1 / 8 * ∑ a, ∑ b, A a b ^ 2 ∧
    ‖h (0, 1) (1, 0)‖ ^ 2 - ‖h (0, 0) (1, 1)‖ ^ 2 = 1 / 4 * A.det ∧
    ‖h (0, 0) (1, 1)‖ + ‖h (0, 1) (1, 0)‖ = 1 / 2 * singularValue A 0 ∧
    1 / 2 * sigmaMin (M.J e) ≤ 1 / 2 * singularValue A 0 := by
  intro O h A
  have hh : h = twoSpin ((O e.1)ᵀ * M.J e * O e.2) := rotated_twoSpin _ _ _
  have hO : ∀ i, O i ∈ specialOrthogonalGroup (Fin 3) ℝ := fun i => adjointRotation_mem (u i)
  have hsum : ‖h (0, 0) (1, 1)‖ + ‖h (0, 1) (1, 0)‖ = 1 / 2 * singularValue A 0 := by
    rw [hh, twoSpin_equal, twoSpin_opposite, singularValue_block]
    ring
  refine ⟨fun i => ⟨hO i, conj_pauli (u i)⟩, fun s t hst => ?_, ?_, ?_, hsum, ?_⟩
  · have h2 : t = flipPair e.1 e.2 s := by
      funext k
      unfold flipPair
      have h2 : ∀ x y : Fin 2, x ≠ y → y = x + 1 := by decide
      split_ifs with hk
      · exact h2 _ _ ((hst k).2 hk)
      · by_contra hc
        exact hk ((hst k).1 (Ne.symm hc))
    rw [rotated_hamiltonian, h2]
    have he' : e ∈ (M.rotate u).edges := he
    rw [hamiltonian_flipPair _ he', ← h2, bond_apply (M.loopless e he), hh, twoSpin_apply,
      ite_eq_left]
    · rfl
    · intro k h3 h4
      by_contra hc
      rcases (hst k).1 hc with h5 | h5
      · exact h3 h5
      · exact h4 h5
  · rw [hh, twoSpin_equal, twoSpin_opposite, (norm_sq_flip _).1, (norm_sq_flip _).2]
    simp only [A, block, Fin.sum_univ_two, submatrix_apply, Fin.castSucc_zero, Fin.castSucc_one]
    ring
  · rw [hh, twoSpin_equal, twoSpin_opposite, (norm_sq_flip _).1, (norm_sq_flip _).2, det_fin_two]
    simp only [A, block, submatrix_apply, Fin.castSucc_zero, Fin.castSucc_one]
    ring
  · rw [← hsum, hh, twoSpin_equal, twoSpin_opposite]
    exact flip_floor _ _ _ (mem_specialOrthogonalGroup_iff.1 (hO e.1)).1
      (mem_specialOrthogonalGroup_iff.1 (hO e.2)).1

/-- **Theorem 1 (ii), equality.** Every coupling tensor has a singular value decomposition
`J = P diag(s₁, s₂, ±s₃) Qᵀ` with rotations `P` and `Q`. If `O₁` sends the third axis to the first
column of `P` and `O₂` sends it to the second column of `Q`, then the largest singular value of the
block equals `σ_min(J)`. Such rotations exist in `SU(2)`, and every such choice attains the floor
for the two pair-flip moduli. -/
theorem theorem_1_ii_equality (J : Matrix (Fin 3) (Fin 3) ℝ) :
    let D := fun ε : ℝ => diagonal ![singularValue J 0, singularValue J 1, ε * singularValue J 2]
    (∃ P ∈ specialOrthogonalGroup (Fin 3) ℝ, ∃ Q ∈ specialOrthogonalGroup (Fin 3) ℝ,
      ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ J = P * D ε * Qᵀ) ∧
    (∀ P ∈ specialOrthogonalGroup (Fin 3) ℝ, ∀ Q ∈ specialOrthogonalGroup (Fin 3) ℝ,
      ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → J = P * D ε * Qᵀ →
      ∀ O₁ ∈ specialOrthogonalGroup (Fin 3) ℝ, ∀ O₂ ∈ specialOrthogonalGroup (Fin 3) ℝ,
        (∀ μ, O₁ μ 2 = P μ 0) → (∀ μ, O₂ μ 2 = Q μ 1) →
        singularValue (block (O₁ᵀ * J * O₂)) 0 = sigmaMin J) ∧
    (∀ P ∈ specialOrthogonalGroup (Fin 3) ℝ, ∀ Q ∈ specialOrthogonalGroup (Fin 3) ℝ,
      ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → J = P * D ε * Qᵀ →
      (∃ u v : specialUnitaryGroup (Fin 2) ℂ,
        (∀ μ, adjointRotation u.1 μ 2 = P μ 0) ∧ ∀ μ, adjointRotation v.1 μ 2 = Q μ 1) ∧
      ∀ u v : specialUnitaryGroup (Fin 2) ℂ,
        (∀ μ, adjointRotation u.1 μ 2 = P μ 0) → (∀ μ, adjointRotation v.1 μ 2 = Q μ 1) →
        ‖rotated (u.1 ⊗ₖ v.1) (twoSpin J) (0, 0) (1, 1)‖
          + ‖rotated (u.1 ⊗ₖ v.1) (twoSpin J) (0, 1) (1, 0)‖ = 1 / 2 * sigmaMin J) := by
  intro D
  have hB : ∀ P ∈ specialOrthogonalGroup (Fin 3) ℝ, ∀ Q ∈ specialOrthogonalGroup (Fin 3) ℝ,
      ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → J = P * D ε * Qᵀ →
      ∀ O₁ ∈ specialOrthogonalGroup (Fin 3) ℝ, ∀ O₂ ∈ specialOrthogonalGroup (Fin 3) ℝ,
        (∀ μ, O₁ μ 2 = P μ 0) → (∀ μ, O₂ μ 2 = Q μ 1) →
        singularValue (block (O₁ᵀ * J * O₂)) 0 = sigmaMin J := by
    intro P hP Q hQ ε hε hJ O₁ hO₁ O₂ hO₂ h₁ h₂
    rw [block_attained (mem_specialOrthogonalGroup_iff.1 hP).1
      (mem_specialOrthogonalGroup_iff.1 hQ).1 (mem_specialOrthogonalGroup_iff.1 hO₁).1
      (mem_specialOrthogonalGroup_iff.1 hO₂).1 hJ h₁ h₂]
    have h3 : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
    rw [abs_mul, h3, one_mul, abs_of_nonneg (singularValue_nonneg J 2)]
    rfl
  refine ⟨exists_svd_rotation J, hB, fun P hP Q hQ ε hε hJ => ⟨?_, fun u v hu hv => ?_⟩⟩
  · have hPP := congrFun (congrFun ((mem_orthogonalGroup_iff' _ _).1
      (mem_specialOrthogonalGroup_iff.1 hP).1) 0) 0
    have hQQ := congrFun (congrFun ((mem_orthogonalGroup_iff' _ _).1
      (mem_specialOrthogonalGroup_iff.1 hQ).1) 1) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_three, transpose_apply, Matrix.one_apply_eq]
      at hPP hQQ
    obtain ⟨u, hu⟩ := exists_su2_axis (fun μ => P μ 0) (by linarith)
    obtain ⟨v, hv⟩ := exists_su2_axis (fun μ => Q μ 1) (by linarith)
    exact ⟨u, v, hu, hv⟩
  · have h := hB P hP Q hQ ε hε hJ _ (adjointRotation_mem u) _ (adjointRotation_mem v) hu hv
    rw [singularValue_block] at h
    rw [rotated_twoSpin, twoSpin_equal, twoSpin_opposite]
    linarith

/-- **Theorem 1 (iii), isotropic Heisenberg coupling.** For `J = J₀ I` both quantities do not depend
on the rotation. -/
theorem theorem_1_iii_heisenberg (J₀ : ℝ) (u v : specialUnitaryGroup (Fin 2) ℂ) :
    singularValue (block ((adjointRotation u.1)ᵀ * (J₀ • 1) * adjointRotation v.1)) 0 = |J₀| ∧
    ‖rotated (u.1 ⊗ₖ v.1) (twoSpin (J₀ • 1)) (0, 0) (1, 1)‖
      + ‖rotated (u.1 ⊗ₖ v.1) (twoSpin (J₀ • 1)) (0, 1) (1, 0)‖ = |J₀| / 2 := by
  have h₁ := (mem_specialOrthogonalGroup_iff.1 (adjointRotation_mem u)).1
  have h₂ := (mem_specialOrthogonalGroup_iff.1 (adjointRotation_mem v)).1
  have h := singularValue_block_heisenberg J₀ h₁ h₂
  refine ⟨h, ?_⟩
  rw [rotated_twoSpin, twoSpin_equal, twoSpin_opposite]
  rw [singularValue_block] at h
  linarith

/-- **Theorem 1 (iii), XXZ and XYZ couplings.** -/
theorem theorem_1_iii_xyz :
    (∀ Jp Jz : ℝ, sigmaMin (diagonal ![Jp, Jp, Jz]) = min |Jp| |Jz|) ∧
    (∀ Jx Jy Jz : ℝ, sigmaMin (diagonal ![Jx, Jy, Jz]) = min (min |Jx| |Jy|) |Jz|) := by
  refine ⟨fun Jp Jz => ?_, sigmaMin_diagonal⟩
  rw [sigmaMin_diagonal, min_self]

/-- **Theorem 1 (iii), Dzyaloshinskii--Moriya couplings.** The tensor `J₀ I + [D]_×` describes
`J₀ S_i · S_j + D · (S_j × S_i)`. Its singular values are `√(J₀² + |D|²)` twice and `|J₀|`, so the
floor of a bond is at least `|J₀| / 2` for every `D`. The last clause says this for the entries of
the full Hamiltonian, with arbitrary fields and arbitrary other bonds. -/
theorem theorem_1_iii_dm :
    (∀ D v : Fin 3 → ℝ, crossMatrix D *ᵥ v = crossProduct D v) ∧
    (∀ J₀ d : ℝ, J₀ • (1 : Matrix (Fin 3) (Fin 3) ℝ) + crossMatrix ![0, 0, d]
      = !![J₀, -d, 0; d, J₀, 0; 0, 0, J₀]) ∧
    (∀ (i j : V), i ≠ j → ∀ (J₀ : ℝ) (D : Fin 3 → ℝ), bond i j (J₀ • 1 + crossMatrix D)
      = (J₀ : ℂ) • ∑ μ, spin i μ * spin j μ
        + ((D 0 : ℂ) • (spin j 1 * spin i 2 - spin j 2 * spin i 1)
          + (D 1 : ℂ) • (spin j 2 * spin i 0 - spin j 0 * spin i 2)
          + (D 2 : ℂ) • (spin j 0 * spin i 1 - spin j 1 * spin i 0))) ∧
    (∀ (J₀ : ℝ) (D : Fin 3 → ℝ),
      singularValue (J₀ • 1 + crossMatrix D) 0 = √(J₀ ^ 2 + (D 0 ^ 2 + D 1 ^ 2 + D 2 ^ 2)) ∧
      singularValue (J₀ • 1 + crossMatrix D) 1 = √(J₀ ^ 2 + (D 0 ^ 2 + D 1 ^ 2 + D 2 ^ 2)) ∧
      singularValue (J₀ • 1 + crossMatrix D) 2 = |J₀|) ∧
    (∀ (M : SpinModel V) (u : V → specialUnitaryGroup (Fin 2) ℂ), ∀ e ∈ M.edges,
      ∀ (J₀ : ℝ) (D : Fin 3 → ℝ), M.J e = J₀ • 1 + crossMatrix D →
      ∀ s t s' t' : Config V, (s, t) ∈ pairSupport e → (s', t') ∈ pairSupport e →
      s e.1 = 0 → s e.2 = 0 → s' e.1 = 0 → s' e.2 = 1 →
      |J₀| / 2 ≤ ‖rotated (siteRotation u) M.hamiltonian s t‖
        + ‖rotated (siteRotation u) M.hamiltonian s' t'‖) := by
  refine ⟨fun D v => ?_, fun J₀ d => ?_, fun i j hij => bond_dm hij,
    fun J₀ D => ⟨dm_max J₀ D, dm_middle J₀ D, dm_min J₀ D⟩,
    fun M u e he J₀ D hJ s t s' t' hst hst' hs1 hs2 hs1' hs2' => ?_⟩
  · rw [cross_apply]
    ext k
    fin_cases k <;> simp [crossMatrix, mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  · rw [dm_entries]
    simp
  · obtain ⟨-, h0, -, -, h1, h2⟩ := theorem_1_ii M u he
    have h3 : sigmaMin (M.J e) = |J₀| := by rw [hJ, dm_min]
    have flip : ∀ x y : Fin 2, x ≠ y → y = x + 1 := by decide
    have t1 : t e.1 = 1 :=
      (flip (s e.1) (t e.1) ((hst e.1).2 (Or.inl rfl))).trans (by rw [hs1]; rfl)
    have t2 : t e.2 = 1 :=
      (flip (s e.2) (t e.2) ((hst e.2).2 (Or.inr rfl))).trans (by rw [hs2]; rfl)
    have t1' : t' e.1 = 1 :=
      (flip (s' e.1) (t' e.1) ((hst' e.1).2 (Or.inl rfl))).trans (by rw [hs1']; rfl)
    have t2' : t' e.2 = 0 :=
      (flip (s' e.2) (t' e.2) ((hst' e.2).2 (Or.inr rfl))).trans (by rw [hs2']; rfl)
    rw [h0 s t hst, h0 s' t' hst', hs1, hs2, hs1', hs2', t1, t2, t1', t2', h1]
    rw [h3] at h2
    linarith

/-- **Theorem 1 (iii), complex conjugation.** Conjugation in the computational basis maps `D` to
`(-D_x, D_y, -D_z)` and `B` to `(B_x, -B_y, B_z)`. If all other terms are real, the reversal of
`D ẑ` on all bonds is complex conjugation. It keeps the spectrum and, for at least one site and `β > 0`, the
least comparison costs. -/
theorem theorem_1_iii_conjugation [Nonempty V] :
    (∀ (i j : V), i ≠ j → ∀ (J₀ : ℝ) (D : Fin 3 → ℝ),
      conjugate (bond i j (J₀ • 1 + crossMatrix D))
        = bond i j (J₀ • 1 + crossMatrix ![-D 0, D 1, -D 2])) ∧
    (∀ B : V → Fin 3 → ℝ, conjugate (zeeman B) = zeeman fun i => ![B i 0, -B i 1, B i 2]) ∧
    (∀ (M M' : SpinModel V) (K : V × V → Matrix (Fin 3) (Fin 3) ℝ) (d : V × V → ℝ),
      M'.edges = M.edges → M'.B = M.B →
      (∀ e ∈ M.edges, M.J e = K e + crossMatrix ![0, 0, d e]) →
      (∀ e ∈ M.edges, M'.J e = K e + crossMatrix ![0, 0, -d e]) →
      (∀ e ∈ M.edges, conjugate (bond e.1 e.2 (K e)) = bond e.1 e.2 (K e)) →
      conjugate (zeeman M.B) = zeeman M.B →
      M'.hamiltonian = conjugate M.hamiltonian ∧
      spectrum ℝ M'.hamiltonian = spectrum ℝ M.hamiltonian ∧
      (∀ β : ℝ, 0 < β → optimalCost β M'.hamiltonian = optimalCost β M.hamiltonian) ∧
      optimalGroundCost M'.hamiltonian = optimalGroundCost M.hamiltonian) := by
  refine ⟨fun i j hij J₀ D => ?_, fun B => ?_, fun M M' K d hE hB hJ hJ' hK hZ => ?_⟩
  · rw [conjugate_bond hij, conjugation_dm]
  · rw [conjugate_zeeman]
    congr 1
    funext i μ
    rw [mulVec_diagonal]
    fin_cases μ <;> simp [conjugationSign]
  · have h : M'.hamiltonian = conjugate M.hamiltonian := by
      unfold SpinModel.hamiltonian
      rw [conjugate_add, conjugate_sum, hB, hZ, hE]
      congr 1
      refine Finset.sum_congr rfl fun e he => ?_
      have hc := conjugation_dm 0 ![0, 0, d e]
      rw [zero_smul, zero_add, zero_add] at hc
      rw [hJ e he, hJ' e he, bond_add, bond_add, conjugate_add, hK e he,
        conjugate_bond (M.loopless e he), hc]
      simp
    exact ⟨h, by rw [h, spectrum_conjugate], fun β _ => by rw [h, optimalCost_conjugate],
      by rw [h, optimalGroundCost_conjugate]⟩

/-- **Theorem 1 (iii), rank-deficient couplings.** If `J` has rank at most two, as for the XY and
Kitaev bonds, then `σ_min(J) = 0`, and some rotations of the two spins remove both pair flips of
this bond: with a singular value decomposition as in part (ii), send the third axis of the first
spin to the first column of `P` and that of the second spin to the second column of `Q`. The last
two clauses are the caveats of the paper. On a triangle of XY bonds these cancellations cannot be
made at the same time on all bonds, and on a single XY bond they leave a flip of a single spin. -/
theorem theorem_1_iii_rank :
    (∀ J : Matrix (Fin 3) (Fin 3) ℝ, J.rank ≤ 2 → sigmaMin J = 0 ∧
      ∃ u v : specialUnitaryGroup (Fin 2) ℂ,
        rotated (u.1 ⊗ₖ v.1) (twoSpin J) (0, 0) (1, 1) = 0 ∧
        rotated (u.1 ⊗ₖ v.1) (twoSpin J) (0, 1) (1, 0) = 0) ∧
    (∀ Jp : ℝ, (diagonal ![Jp, Jp, 0]).rank ≤ 2) ∧
    (∀ K : ℝ, (diagonal ![K, 0, 0]).rank ≤ 2 ∧ (diagonal ![0, K, 0]).rank ≤ 2 ∧
      (diagonal ![0, 0, K]).rank ≤ 2) ∧
    (∀ (J P Q : Matrix (Fin 3) (Fin 3) ℝ) (ε : ℝ), J.rank ≤ 2 →
      P ∈ specialOrthogonalGroup (Fin 3) ℝ → Q ∈ specialOrthogonalGroup (Fin 3) ℝ →
      (ε = 1 ∨ ε = -1) →
      J = P * diagonal ![singularValue J 0, singularValue J 1, ε * singularValue J 2] * Qᵀ →
      ∀ u v : specialUnitaryGroup (Fin 2) ℂ,
        (∀ μ, adjointRotation u.1 μ 2 = P μ 0) → (∀ μ, adjointRotation v.1 μ 2 = Q μ 1) →
        rotated (u.1 ⊗ₖ v.1) (twoSpin J) (0, 0) (1, 1) = 0 ∧
        rotated (u.1 ⊗ₖ v.1) (twoSpin J) (0, 1) (1, 0) = 0) ∧
    (∃ M : SpinModel (Fin 3), M.edges = {(0, 1), (1, 2), (2, 0)} ∧
      (∀ e ∈ M.edges, M.J e = diagonal ![1, 1, 0]) ∧
      ∀ u : Fin 3 → specialUnitaryGroup (Fin 2) ℂ, ∃ e ∈ M.edges,
        rotated ((u e.1).1 ⊗ₖ (u e.2).1) (twoSpin (M.J e)) (0, 0) (1, 1) ≠ 0 ∨
        rotated ((u e.1).1 ⊗ₖ (u e.2).1) (twoSpin (M.J e)) (0, 1) (1, 0) ≠ 0) ∧
    (∀ u v : specialUnitaryGroup (Fin 2) ℂ,
      rotated (u.1 ⊗ₖ v.1) (twoSpin (diagonal ![1, 1, 0])) (0, 0) (1, 1) = 0 →
      rotated (u.1 ⊗ₖ v.1) (twoSpin (diagonal ![1, 1, 0])) (0, 1) (1, 0) = 0 →
      rotated (u.1 ⊗ₖ v.1) (twoSpin (diagonal ![1, 1, 0])) (0, 0) (0, 1) ≠ 0) := by
  have hzero : ∀ (J P Q : Matrix (Fin 3) (Fin 3) ℝ) (ε : ℝ), J.rank ≤ 2 →
      P ∈ specialOrthogonalGroup (Fin 3) ℝ → Q ∈ specialOrthogonalGroup (Fin 3) ℝ →
      (ε = 1 ∨ ε = -1) →
      J = P * diagonal ![singularValue J 0, singularValue J 1, ε * singularValue J 2] * Qᵀ →
      ∀ u v : specialUnitaryGroup (Fin 2) ℂ,
        (∀ μ, adjointRotation u.1 μ 2 = P μ 0) → (∀ μ, adjointRotation v.1 μ 2 = Q μ 1) →
        rotated (u.1 ⊗ₖ v.1) (twoSpin J) (0, 0) (1, 1) = 0 ∧
        rotated (u.1 ⊗ₖ v.1) (twoSpin J) (0, 1) (1, 0) = 0 := by
    intro J P Q ε hJ hP hQ hε hD u v hu hv
    have h := ((theorem_1_ii_equality J).2.2 P hP Q hQ ε hε hD).2 u v hu hv
    rw [sigmaMin_of_rank hJ, mul_zero] at h
    have h2 := (add_eq_zero_iff_of_nonneg (norm_nonneg _) (norm_nonneg _)).1 h
    exact ⟨norm_eq_zero.1 h2.1, norm_eq_zero.1 h2.2⟩
  refine ⟨fun J hJ => ⟨sigmaMin_of_rank hJ, ?_⟩, fun Jp => rank_diagonal_le 2 rfl,
    fun K => ⟨rank_diagonal_le 1 rfl, rank_diagonal_le 0 rfl, rank_diagonal_le 0 rfl⟩, hzero,
    ⟨⟨{(0, 1), (1, 2), (2, 0)}, fun _ => diagonal ![1, 1, 0], fun _ _ => 0, by decide, by decide⟩,
      rfl, fun _ _ => rfl, fun u => ?_⟩, fun u v h1 h2 => ?_⟩
  · obtain ⟨P, hP, Q, hQ, ε, hε, hD⟩ := (theorem_1_ii_equality J).1
    obtain ⟨u, v, hu, hv⟩ := ((theorem_1_ii_equality J).2.2 P hP Q hQ ε hε hD).1
    exact ⟨u, v, hzero J P Q ε hJ hP hQ hε hD u v hu hv⟩
  · by_contra hc
    push Not at hc
    refine xy_triangle (fun i => adjointRotation (u i).1)
      (fun i => (mem_specialOrthogonalGroup_iff.1 (adjointRotation_mem (u i))).1)
      fun i j hij => ?_
    have h := hc (i, j) hij
    rwa [rotated_twoSpin, twoSpin_equal, twoSpin_opposite] at h
  · rw [rotated_twoSpin, twoSpin_equal] at h1
    rw [rotated_twoSpin, twoSpin_opposite] at h2
    rw [rotated_twoSpin, twoSpin_apply]
    have h3 := xy_single_flip (mem_specialOrthogonalGroup_iff.1 (adjointRotation_mem u)).1
      (mem_specialOrthogonalGroup_iff.1 (adjointRotation_mem v)).1 h1 h2
    intro h0
    have e1 := congrArg Complex.re h0
    have e2 := congrArg Complex.im h0
    simp [pauli, Fin.sum_univ_three, -Matrix.mul_apply] at e1 e2
    rcases h3 with h3 | h3
    · exact h3 e1
    · exact h3 e2

/-- **Theorem 1 (iii), cancellation.** If `J` has rank at most two, as for the XY and Kitaev bonds,
then `σ_min(J) = 0`, and some rotations of the two spins remove both pair flips of this bond. -/
theorem theorem_1_iii_cancellation :
    (∀ J : Matrix (Fin 3) (Fin 3) ℝ, J.rank ≤ 2 → sigmaMin J = 0 ∧
      ∃ u v : specialUnitaryGroup (Fin 2) ℂ,
        rotated (u.1 ⊗ₖ v.1) (twoSpin J) (0, 0) (1, 1) = 0 ∧
        rotated (u.1 ⊗ₖ v.1) (twoSpin J) (0, 1) (1, 0) = 0) ∧
    (∀ Jp : ℝ, (diagonal ![Jp, Jp, 0]).rank ≤ 2) ∧
    (∀ K : ℝ, (diagonal ![K, 0, 0]).rank ≤ 2 ∧ (diagonal ![0, K, 0]).rank ≤ 2 ∧
      (diagonal ![0, 0, K]).rank ≤ 2) :=
  ⟨theorem_1_iii_rank.1, theorem_1_iii_rank.2.1, theorem_1_iii_rank.2.2.1⟩

/-- An example with all data at once: a triangle with Heisenberg and Dzyaloshinskii--Moriya
couplings on all bonds and a field in the `x` direction. -/
noncomputable def triangle : SpinModel (Fin 3) where
  edges := {(0, 1), (1, 2), (2, 0)}
  J _ := 1 + crossMatrix ![0, 0, 1 / 5]
  B _ := ![1, 0, 0]
  loopless := by decide
  simple := by decide

/-- The conditions of Theorem 1 hold together in the example, and its floor is positive there: each
of the three bonds keeps two-spin-flip moduli of sum at least `1/2` under every rotation. -/
theorem theorem_1_example (u : Fin 3 → specialUnitaryGroup (Fin 2) ℂ) :
    triangle.edges.card = 3 ∧ (∀ e ∈ triangle.edges, sigmaMin (triangle.J e) = 1) ∧
    ∀ e ∈ triangle.edges,
      1 / 2 ≤ ‖rotated ((u e.1).1 ⊗ₖ (u e.2).1) (twoSpin (triangle.J e)) (0, 0) (1, 1)‖
        + ‖rotated ((u e.1).1 ⊗ₖ (u e.2).1) (twoSpin (triangle.J e)) (0, 1) (1, 0)‖ := by
  have hJ : ∀ e, triangle.J e = (1 : ℝ) • 1 + crossMatrix ![0, 0, 1 / 5] := fun e => by
    rw [one_smul]
    rfl
  refine ⟨by decide, fun e _ => ?_, fun e he => ?_⟩
  · rw [hJ, dm_min, abs_one]
  · obtain ⟨-, -, -, -, h1, h2⟩ := theorem_1_ii triangle u he
    have h3 : sigmaMin (triangle.J e) = 1 := by rw [hJ, dm_min, abs_one]
    rw [h1]
    rw [h3] at h2
    linarith

end SignFloor
