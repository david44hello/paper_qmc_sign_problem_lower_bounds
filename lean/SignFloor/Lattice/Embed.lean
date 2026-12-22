/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SignFloor.Paper.Theorem2

/-!
# Operators on a subset of the sites

An operator on the sites `W` acts on a larger set `V` of sites along an injective map `W → V`, as
the tensor product with the identity on the other sites. The least eigenvalue does not decrease.
-/

@[expose] public section

open Matrix
open scoped Kronecker ComplexOrder

namespace SignFloor

section Shift

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] in
theorem isHermitian_ofReal_smul_one (r : ℝ) : ((r : ℂ) • (1 : Matrix n n ℂ)).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [conjTranspose_smul, conjTranspose_one, RCLike.star_def, Complex.conj_ofReal]

/-- A Hermitian matrix minus its least eigenvalue is positive semidefinite. -/
theorem posSemidef_sub_minEigenvalue {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    (H - (minEigenvalue H : ℂ) • (1 : Matrix n n ℂ)).PosSemidef := by
  rw [posSemidef_iff_isHermitian_and_spectrum_nonneg]
  refine ⟨hH.sub (isHermitian_ofReal_smul_one _), ?_⟩
  have h1 : (minEigenvalue H : ℂ) • (1 : Matrix n n ℂ) = algebraMap ℂ _ (minEigenvalue H : ℂ) := by
    ext i j
    simp [Matrix.algebraMap_matrix_apply, Matrix.one_apply]
  rw [h1, ← spectrum.sub_singleton_eq]
  rintro x ⟨y, hy, z, hz, rfl⟩
  obtain rfl := hz
  rw [hH.spectrum_eq_image_range] at hy
  obtain ⟨_, ⟨i, rfl⟩, rfl⟩ := hy
  exact sub_nonneg.2 (Complex.real_le_real.2
    (csInf_le Matrix.finite_real_spectrum.bddBelow (hH.eigenvalues_mem_spectrum_real i)))

/-- If `H - r` is positive semidefinite, the least eigenvalue of `H` is at least `r`. -/
theorem le_minEigenvalue [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) {r : ℝ}
    (h : (H - (r : ℂ) • (1 : Matrix n n ℂ)).PosSemidef) : r ≤ minEigenvalue H := by
  obtain ⟨φ, h1, h2⟩ := exists_ground_vector hH
  have h3 := h.re_dotProduct_nonneg φ
  rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul] at h3
  have h4 : star φ ⬝ᵥ φ = ((∑ a, ‖φ a‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h4, h1] at h3
  simp only [smul_eq_mul, ← Complex.ofReal_mul, map_sub, RCLike.re_to_complex,
    Complex.ofReal_re] at h3
  linarith

end Shift

section Embed

variable {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]

/-- A configuration on `V` as a configuration on `W` and one on the sites outside the range. -/
def splitConfig (φ : W → V) (s : Config V) : Config W × ({v : V // v ∉ Set.range φ} → Fin 2) :=
  (s ∘ φ, fun v => s v.1)

omit [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] in
theorem splitConfig_injective (φ : W → V) : Function.Injective (splitConfig φ) := by
  intro s t h
  funext v
  by_cases hv : v ∈ Set.range φ
  · obtain ⟨w, rfl⟩ := hv
    exact congrFun (congrArg Prod.fst h) w
  · exact congrFun (congrArg Prod.snd h) ⟨v, hv⟩

/-- The operator `A ⊗ 1` on `V`, where `A` acts on the sites `φ w`. -/
noncomputable def embed (φ : W → V) (A : Op W) : Op V :=
  open Classical in
  (A ⊗ₖ (1 : Matrix ({v : V // v ∉ Set.range φ} → Fin 2) _ ℂ)).submatrix (splitConfig φ)
    (splitConfig φ)

omit [DecidableEq W] in
theorem embed_apply (φ : W → V) (A : Op W) (s t : Config V) :
    embed φ A s t = open Classical in
      if ∀ v, v ∉ Set.range φ → s v = t v then A (s ∘ φ) (t ∘ φ) else 0 := by
  classical
  unfold embed
  rw [submatrix_apply, kronecker_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  exact if_congr ⟨fun h v hv => congrFun h ⟨v, hv⟩, fun h => funext fun v => h v.1 v.2⟩ rfl rfl

omit [DecidableEq W] in
theorem embed_one (φ : W → V) : embed φ (1 : Op W) = 1 := by
  classical
  unfold embed
  rw [one_kronecker_one]
  exact submatrix_one _ (splitConfig_injective φ)

omit [DecidableEq W] in
theorem embed_add (φ : W → V) (A B : Op W) : embed φ (A + B) = embed φ A + embed φ B := by
  ext s t
  simp only [embed_apply, Matrix.add_apply]
  split_ifs <;> simp

omit [DecidableEq W] in
theorem embed_smul (φ : W → V) (c : ℂ) (A : Op W) : embed φ (c • A) = c • embed φ A := by
  ext s t
  simp only [embed_apply, Matrix.smul_apply]
  split_ifs <;> simp

/-- `embed φ` as a linear map. -/
noncomputable def embedLin (φ : W → V) : Op W →ₗ[ℂ] Op V where
  toFun := embed φ
  map_add' := embed_add φ
  map_smul' := embed_smul φ

omit [DecidableEq W] in
theorem embed_sum (φ : W → V) {κ : Type*} (s : Finset κ) (A : κ → Op W) :
    embed φ (∑ k ∈ s, A k) = ∑ k ∈ s, embed φ (A k) :=
  map_sum (embedLin φ) A s

omit [DecidableEq W] in
theorem embed_sub (φ : W → V) (A B : Op W) : embed φ (A - B) = embed φ A - embed φ B :=
  map_sub (embedLin φ) A B

omit [DecidableEq W] in
theorem embed_posSemidef (φ : W → V) {A : Op W} (hA : A.PosSemidef) : (embed φ A).PosSemidef := by
  classical
  exact (hA.kronecker PosSemidef.one).submatrix _

omit [DecidableEq W] in
theorem embed_isHermitian (φ : W → V) {A : Op W} (hA : A.IsHermitian) :
    (embed φ A).IsHermitian := by
  ext s t
  rw [conjTranspose_apply, embed_apply, embed_apply]
  by_cases h : ∀ v, v ∉ Set.range φ → s v = t v
  · rw [ite_eq_left h, ite_eq_left fun v hv => (h v hv).symm]
    exact hA.apply _ _
  · rw [ite_eq_right h, ite_eq_right fun h' => h fun v hv => (h' v hv).symm, star_zero]

/-- The least eigenvalue does not decrease when sites are added. -/
theorem minEigenvalue_le_embed (φ : W → V) {A : Op W} (hA : A.IsHermitian) :
    minEigenvalue A ≤ minEigenvalue (embed φ A) := by
  refine le_minEigenvalue (embed_isHermitian φ hA) ?_
  have h := embed_posSemidef φ (posSemidef_sub_minEigenvalue hA)
  rwa [embed_sub, embed_smul, embed_one] at h

theorem embed_onSite_mul {φ : W → V} (hφ : Function.Injective φ) {i j : W} (hij : i ≠ j)
    (a b : Matrix (Fin 2) (Fin 2) ℂ) :
    embed φ (onSite i a * onSite j b) = onSite (φ i) a * onSite (φ j) b := by
  ext s t
  rw [embed_apply, onSite_mul_onSite hij, onSite_mul_onSite (hφ.ne hij)]
  by_cases h : ∀ k, k ≠ φ i → k ≠ φ j → s k = t k
  · rw [ite_eq_left h, ite_eq_left fun v hv =>
      h v (fun e => hv ⟨i, e.symm⟩) fun e => hv ⟨j, e.symm⟩]
    exact ite_eq_left fun k h1 h2 => h (φ k) (hφ.ne h1) (hφ.ne h2)
  · rw [ite_eq_right h]
    by_cases h' : ∀ v, v ∉ Set.range φ → s v = t v
    · rw [ite_eq_left h']
      refine ite_eq_right fun h2 => h fun k h3 h4 => ?_
      by_cases hk : k ∈ Set.range φ
      · obtain ⟨w, rfl⟩ := hk
        exact h2 w (fun e => h3 (congrArg φ e)) fun e => h4 (congrArg φ e)
      · exact h' k hk
    · exact ite_eq_right h'

theorem embed_bond {φ : W → V} (hφ : Function.Injective φ) {i j : W} (hij : i ≠ j)
    (J : Matrix (Fin 3) (Fin 3) ℝ) : embed φ (bond i j J) = bond (φ i) (φ j) J := by
  unfold bond spin
  simp only [embed_sum, embed_smul, smul_mul_smul_comm, embed_onSite_mul hφ hij]

/-- A sum of bonds with real weights is Hermitian. -/
theorem sum_bond_isHermitian {κ : Type*} (s : Finset κ) (i j : κ → V) (hij : ∀ k, i k ≠ j k)
    (a : κ → ℝ) (J : κ → Matrix (Fin 3) (Fin 3) ℝ) :
    (∑ k ∈ s, (a k : ℂ) • bond (i k) (j k) (J k)).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [conjTranspose_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [conjTranspose_smul, (bond_isHermitian (hij k) _).eq, RCLike.star_def, Complex.conj_ofReal]

/-- The least eigenvalue of a weighted sum of bonds does not decrease when the sites are mapped into
a larger system by an injective map. -/
theorem minEigenvalue_sum_bond_le {φ : W → V} (hφ : Function.Injective φ) {κ : Type*}
    (s : Finset κ) (i j : κ → W) (hij : ∀ k, i k ≠ j k) (a : κ → ℝ)
    (J : κ → Matrix (Fin 3) (Fin 3) ℝ) :
    minEigenvalue (∑ k ∈ s, (a k : ℂ) • bond (i k) (j k) (J k))
      ≤ minEigenvalue (∑ k ∈ s, (a k : ℂ) • bond (φ (i k)) (φ (j k)) (J k)) := by
  have h := minEigenvalue_le_embed φ (sum_bond_isHermitian s i j hij a J)
  rw [embed_sum] at h
  simpa only [embed_smul, embed_bond hφ (hij _)] using h

end Embed

end SignFloor
