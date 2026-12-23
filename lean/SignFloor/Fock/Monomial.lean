/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SignFloor.Fock.Orbital

/-!
# Invariance and continuity of the comparison cost of orbital rotations
-/

@[expose] public section

open Matrix

namespace SignFloor

variable {M : ℕ} {u v : Matrix (Fin M) (Fin M) ℂ} {G : Op (Mode M)}

section Invariance

theorem ImplementsOrbitals.mul {u' v' : Matrix (Fin M) (Fin M) ℂ} {G' : Op (Mode M)}
    (h : ImplementsOrbitals u v G) (h' : ImplementsOrbitals u' v' G') :
    ImplementsOrbitals (u * u') (v * v') (G * G') := by
  have h1 : ∀ (w w' : Matrix (Fin M) (Fin M) ℂ) (f : Fin M → Mode M),
      (∀ i, Gᴴ * annihilate (f i) * G = ∑ p, w i p • annihilate (f p)) →
      (∀ i, G'ᴴ * annihilate (f i) * G' = ∑ p, w' i p • annihilate (f p)) →
      ∀ i, (G * G')ᴴ * annihilate (f i) * (G * G') = ∑ p, (w * w') i p • annihilate (f p) := by
    intro w w' f h2 h3 i
    calc (G * G')ᴴ * annihilate (f i) * (G * G')
        = G'ᴴ * (Gᴴ * annihilate (f i) * G) * G' := by
          rw [conjTranspose_mul]
          simp only [Matrix.mul_assoc]
      _ = ∑ p, (w * w') i p • annihilate (f p) := by
          rw [h2, Matrix.mul_sum, Matrix.sum_mul]
          simp only [Matrix.mul_smul, Matrix.smul_mul, h3, Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Matrix.mul_apply, Finset.sum_smul]
  exact ⟨mul_mem h.unitary h'.unitary, h1 u u' up h.up_eq h'.up_eq,
    h1 v v' down h.down_eq h'.down_eq⟩

theorem ImplementsOrbitals.occupation_up (h : ImplementsOrbitals u v G) {σ : Equiv.Perm (Fin M)}
    {θ : Fin M → ℂ} (h1 : ∀ i, ‖θ i‖ = 1) (h2 : ∀ i p, u i p = if p = σ i then θ i else 0)
    {s t : Config (Mode M)} (hst : G s t ≠ 0) (i : Fin M) : s (up i) = t (up (σ i)) := by
  have h3 : rotated G (number (up i)) = number (up (σ i)) := by
    rw [h.rotated_number_up, Finset.sum_eq_single (σ i, σ i)]
    · rw [h2, ite_eq_left rfl, Complex.star_def, Complex.conj_mul', h1]
      simp [number]
    · intro x _ hx
      by_cases h4 : x.1 = σ i
      · by_cases h5 : x.2 = σ i
        · exact absurd (Prod.ext h4 h5) hx
        · rw [h2 i x.2, ite_eq_right h5, mul_zero, zero_smul]
      · rw [h2 i x.1, ite_eq_right h4, star_zero, zero_mul, zero_smul]
    · simp
  rw [number_eq, number_eq] at h3
  have h4 := diagonal_mul_eq h.unitary h3 hst
  exact Fin.ext (by exact_mod_cast h4)

theorem ImplementsOrbitals.occupation_down (h : ImplementsOrbitals u v G)
    {σ : Equiv.Perm (Fin M)} {θ : Fin M → ℂ} (h1 : ∀ i, ‖θ i‖ = 1)
    (h2 : ∀ i p, v i p = if p = σ i then θ i else 0) {s t : Config (Mode M)} (hst : G s t ≠ 0)
    (i : Fin M) : s (down i) = t (down (σ i)) := by
  have h3 : rotated G (number (down i)) = number (down (σ i)) := by
    rw [h.rotated_number_down, Finset.sum_eq_single (σ i, σ i)]
    · rw [h2, ite_eq_left rfl, Complex.star_def, Complex.conj_mul', h1]
      simp [number]
    · intro x _ hx
      by_cases h4 : x.1 = σ i
      · by_cases h5 : x.2 = σ i
        · exact absurd (Prod.ext h4 h5) hx
        · rw [h2 i x.2, ite_eq_right h5, mul_zero, zero_smul]
      · rw [h2 i x.1, ite_eq_right h4, star_zero, zero_mul, zero_smul]
    · simp
  rw [number_eq, number_eq] at h3
  have h4 := diagonal_mul_eq h.unitary h3 hst
  exact Fin.ext (by exact_mod_cast h4)

/-- The permutation of the modes that acts as `σ` on spin up and as `τ` on spin down. -/
def modePerm (σ τ : Equiv.Perm (Fin M)) : Equiv.Perm (Mode M) :=
  modeEquiv.trans ((Equiv.sumCongr σ τ).trans modeEquiv.symm)

theorem modePerm_up (σ τ : Equiv.Perm (Fin M)) (i : Fin M) : modePerm σ τ (up i) = up (σ i) := rfl

theorem modePerm_down (σ τ : Equiv.Perm (Fin M)) (i : Fin M) :
    modePerm σ τ (down i) = down (τ i) := rfl

/-- The permutation of the occupations that belongs to a permutation of the modes. -/
def configPerm (σ τ : Equiv.Perm (Fin M)) : Equiv.Perm (Config (Mode M)) :=
  Equiv.arrowCongr (modePerm σ τ).symm (Equiv.refl (Fin 2))

theorem configPerm_apply (σ τ : Equiv.Perm (Fin M)) (t : Config (Mode M)) (p : Mode M) :
    configPerm σ τ t p = t (modePerm σ τ p) := rfl

theorem inSector_configPerm (σ τ : Equiv.Perm (Fin M)) (a b : ℕ) (t : Config (Mode M)) :
    InSector a b t ↔ InSector a b (configPerm σ τ t) := by
  have h1 : upCount (configPerm σ τ t) = upCount t := by
    unfold upCount
    simp only [configPerm_apply, modePerm_up]
    exact Equiv.sum_comp σ fun i => (t (up i) : ℕ)
  have h2 : downCount (configPerm σ τ t) = downCount t := by
    unfold downCount
    simp only [configPerm_apply, modePerm_down]
    exact Equiv.sum_comp τ fun i => (t (down i) : ℕ)
  unfold InSector
  rw [h1, h2]

/-- The cost does not change under permutations of the new orbitals and changes of their phases. -/
theorem orbitalCost_mul_monomial {m m' : Matrix (Fin M) (Fin M) ℂ}
    (hu : u ∈ unitaryGroup (Fin M) ℂ) (hv : v ∈ unitaryGroup (Fin M) ℂ)
    (hm : m ∈ unitaryGroup (Fin M) ℂ) (hm' : m' ∈ unitaryGroup (Fin M) ℂ) (h : IsMonomial m)
    (h' : IsMonomial m') (T : Matrix (Fin M) (Fin M) ℂ) (U : ℝ) (a b : ℕ) (β : ℝ) :
    orbitalCost T U a b β (u * m) (v * m') = orbitalCost T U a b β u v := by
  obtain ⟨G, hG⟩ := exists_implementsOrbitals hu hv
  obtain ⟨W, hW⟩ := exists_implementsOrbitals hm hm'
  obtain ⟨σ, θ, h1, h2⟩ := h
  obtain ⟨τ, η, h3, h4⟩ := h'
  have h5 : orbitalHubbard T U (u * m) (v * m') = rotated W (orbitalHubbard T U u v) := by
    rw [← (hG.mul hW).rotated_hubbard T U, ← hG.rotated_hubbard T U]
    unfold rotated
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have h6 := hW.sector hm hm' a b
  let π : Equiv.Perm {s : Config (Mode M) // InSector a b s} :=
    (configPerm σ τ).subtypeEquiv (inSector_configPerm σ τ a b)
  have h7 : ∀ s t, restrict (InSector a b) W s t ≠ 0 → s = π t := by
    intro s t hst
    refine Subtype.ext (funext fun p => ?_)
    change s.1 p = t.1 (modePerm σ τ p)
    rcases mode_cases p with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact hW.occupation_up h1 h2 hst i
    · exact hW.occupation_down h3 h4 hst i
  unfold orbitalCost
  rw [h5, restrict_rotated h6, comparison_rotated_monomial (restrict_unitary hW.unitary h6) π h7,
    freeEnergy_submatrix]

end Invariance

section Continuity

theorem continuous_exp_matrix {n : Type*} [Fintype n] [DecidableEq n] :
    Continuous fun A : Matrix n n ℂ => NormedSpace.exp A := by
  letI : NormedRing (Matrix n n ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℂ (Matrix n n ℂ) := Matrix.linftyOpNormedAlgebra
  letI : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
  exact NormedSpace.exp_continuous

theorem continuous_comparison {n : Type*} [DecidableEq n] :
    Continuous (comparison : Matrix n n ℂ → Matrix n n ℂ) := by
  refine continuous_matrix fun s t => ?_
  unfold comparison
  by_cases h : s = t
  · simp only [h, ite_true]
    exact continuous_id.matrix_elem t t
  · simp only [h, ite_false]
    exact (Complex.continuous_ofReal.comp (continuous_id.matrix_elem s t).norm).neg

theorem continuous_smul_matrix {X n : Type*} [TopologicalSpace X] {f : X → ℂ} (hf : Continuous f)
    (A : Matrix n n ℂ) : Continuous fun x => f x • A :=
  continuous_matrix fun s t => hf.mul (continuous_const (y := A s t))

theorem continuous_const_smul_matrix {X n : Type*} [TopologicalSpace X] {F : X → Matrix n n ℂ}
    (hF : Continuous F) (c : ℂ) : Continuous fun x => c • F x :=
  continuous_matrix fun s t => (continuous_const (y := c)).mul (hF.matrix_elem s t)

/-- The partition function of the comparison matrix of a diagonal block is continuous. -/
theorem continuous_trace_comparison {X n : Type*} [TopologicalSpace X] [Fintype n] [DecidableEq n]
    {P : n → Prop} [DecidablePred P] {F : X → Matrix n n ℂ} (hF : Continuous F) (c : ℂ) :
    Continuous fun x => (trace (NormedSpace.exp (c • comparison (restrict P (F x))))).re := by
  have h1 : Continuous fun x => restrict P (F x) := hF.matrix_submatrix _ _
  have h2 : Continuous fun x => comparison (restrict P (F x)) := continuous_comparison.comp h1
  have h3 := continuous_exp_matrix.comp (continuous_const_smul_matrix h2 c)
  exact Complex.continuous_re.comp h3.matrix_trace

theorem continuous_orbitalHubbard (T : Matrix (Fin M) (Fin M) ℂ) (U : ℝ) :
    Continuous fun w : Matrix (Fin M) (Fin M) ℂ × Matrix (Fin M) (Fin M) ℂ =>
      orbitalHubbard T U w.1 w.2 := by
  have h1 : ∀ i p, Continuous fun w : Matrix (Fin M) (Fin M) ℂ × Matrix (Fin M) (Fin M) ℂ =>
      w.1 i p := fun i p => continuous_fst.matrix_elem i p
  have h2 : ∀ i p, Continuous fun w : Matrix (Fin M) (Fin M) ℂ × Matrix (Fin M) (Fin M) ℂ =>
      w.2 i p := fun i p => continuous_snd.matrix_elem i p
  unfold orbitalHubbard interactionTensor
  refine Continuous.add ?_ ?_
  · refine continuous_finset_sum _ fun p _ => continuous_finset_sum _ fun q _ => ?_
    refine Continuous.add ?_ ?_
    · refine continuous_smul_matrix ?_ _
      exact ((continuous_fst.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul
        continuous_fst).matrix_elem p q
    · refine continuous_smul_matrix ?_ _
      exact ((continuous_snd.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul
        continuous_snd).matrix_elem p q
  · refine continuous_finset_sum _ fun p _ => continuous_finset_sum _ fun q _ =>
      continuous_finset_sum _ fun r _ => continuous_finset_sum _ fun s _ => ?_
    refine continuous_smul_matrix (continuous_const.mul ?_) _
    exact continuous_finset_sum _ fun i _ =>
      ((h1 i p).star.mul (h1 i q)).mul ((h2 i r).star.mul (h2 i s))

theorem continuous_on_unitary {B : Type*} [TopologicalSpace B]
    {F : Matrix (Fin M) (Fin M) ℂ → Matrix (Fin M) (Fin M) ℂ → B}
    (hF : Continuous fun w : Matrix (Fin M) (Fin M) ℂ × Matrix (Fin M) (Fin M) ℂ => F w.1 w.2) :
    Continuous fun w : unitaryGroup (Fin M) ℂ × unitaryGroup (Fin M) ℂ => F w.1.1 w.2.1 :=
  hF.comp ((continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd))

theorem continuous_orbitalHubbard_unitary (T : Matrix (Fin M) (Fin M) ℂ) (U : ℝ) :
    Continuous fun w : unitaryGroup (Fin M) ℂ × unitaryGroup (Fin M) ℂ =>
      orbitalHubbard T U w.1.1 w.2.1 :=
  continuous_on_unitary (F := orbitalHubbard T U) (continuous_orbitalHubbard T U)

theorem continuous_orbitalCost {T : Matrix (Fin M) (Fin M) ℂ} (hT : T.IsHermitian) (U : ℝ)
    (a b : ℕ) (β : ℝ) :
    Continuous fun w : unitaryGroup (Fin M) ℂ × unitaryGroup (Fin M) ℂ =>
      orbitalCost T U a b β w.1.1 w.2.1 := by
  unfold orbitalCost
  refine continuous_const.sub ?_
  rcases isEmpty_or_nonempty {s : Config (Mode M) // InSector a b s} with h | h
  · refine continuous_const.congr (f := fun _ => freeEnergy M β
      (0 : Matrix {s : Config (Mode M) // InSector a b s} _ ℂ)) fun w => ?_
    congr 1
    exact Subsingleton.elim _ _
  · unfold freeEnergy
    refine Continuous.div_const (Continuous.neg (Continuous.log ?_ fun w => ?_)) _
    · exact continuous_trace_comparison (continuous_orbitalHubbard_unitary T U) _
    · rw [← Complex.ofReal_neg]
      exact (trace_exp_pos (comparison_isHermitian (restrict_isHermitian
        (orbitalHubbard_isHermitian hT U w.1.2 w.2.2))) (-β)).ne'

theorem continuous_participation : Continuous (participation : Matrix (Fin M) (Fin M) ℂ → ℝ) := by
  unfold participation
  exact Continuous.div_const (continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun p _ =>
    ((continuous_id.matrix_elem i p).norm.pow 4)) _

theorem isCompact_unitaryGroup (n : Type*) [Fintype n] [DecidableEq n] :
    IsCompact (unitaryGroup n ℂ : Set (Matrix n n ℂ)) := by
  have h1 : IsCompact (Set.univ.pi fun _ : n => Set.univ.pi fun _ : n =>
      Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  refine h1.of_isClosed_subset ?_ fun W hW i _ j _ => ?_
  · have h2 : (unitaryGroup n ℂ : Set (Matrix n n ℂ)) = {W | W * Wᴴ = 1} := by
      ext W
      exact mem_unitaryGroup_iff
    rw [h2]
    exact isClosed_eq (continuous_id.matrix_mul continuous_id.matrix_conjTranspose)
      continuous_const
  · rw [mem_closedBall_zero_iff]
    exact entry_norm_bound_of_unitary hW i j

instance : CompactSpace (unitaryGroup (Fin M) ℂ) :=
  isCompact_iff_compactSpace.1 (isCompact_unitaryGroup (Fin M))

end Continuity

end SignFloor
