/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SignFloor.Paper.Theorem3
public import SignFloor.Paper.Theorem6
public import SignFloor.Cluster.Schatten

/-!
# Remarks on clusters that precede Theorem 3
-/

@[expose] public section

open Matrix

namespace SignFloor

section Phases

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A phase turns a unitary matrix into one of determinant one. -/
theorem cluster_phase_scalar {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) :
    ∃ z : ℂ, star z * z = 1 ∧ z • U ∈ specialUnitaryGroup n ℂ := by
  rcases isEmpty_or_nonempty n with h | h
  · refine ⟨1, by simp, ?_⟩
    rw [Subsingleton.elim ((1 : ℂ) • U) 1]
    exact one_mem _
  have hn : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h1 : ‖U.det‖ = 1 := by
    have h2 := congrArg det (mem_unitaryGroup_iff.1 hU)
    rw [det_mul, det_one, star_eq_conjTranspose, det_conjTranspose, Complex.star_def,
      Complex.mul_conj'] at h2
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by exact_mod_cast h2)
  have h0 : U.det ≠ 0 := norm_ne_zero_iff.1 (by rw [h1]; exact one_ne_zero)
  obtain ⟨z, hz⟩ : ∃ z, z = Complex.exp (-(Complex.log U.det / Fintype.card n)) := ⟨_, rfl⟩
  have h2 : z ^ Fintype.card n * U.det = 1 := by
    rw [hz, ← Complex.exp_nat_mul, mul_neg, mul_div_cancel₀ _ hn, Complex.exp_neg,
      Complex.exp_log h0, inv_mul_cancel₀ h0]
  have h3 : star z * z = 1 := by
    have h4 := congrArg norm h2
    rw [norm_mul, norm_pow, h1, mul_one, norm_one] at h4
    rw [Complex.star_def, Complex.conj_mul',
      (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).1 h4]
    simp
  refine ⟨z, h3, mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff'.2 ?_, ?_⟩⟩
  · change (z • U)ᴴ * (z • U) = 1
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h3, one_smul]
    exact mem_unitaryGroup_iff'.1 hU
  · rw [det_smul, h2]

/-- The phases of the cluster unitaries cancel: products of unitary matrices of the clusters and
products of unitary matrices of determinant one give the same rotated Hamiltonians, for every
Hamiltonian of all clusters. (The other inclusion is clear.) -/
theorem cluster_phase {κ : Type*} [Fintype κ] {X : κ → Type*} [∀ k, Fintype (X k)]
    [∀ k, DecidableEq (X k)] [DecidableEq κ] {U : ∀ k, Matrix (X k) (X k) ℂ}
    (hU : ∀ k, U k ∈ unitaryGroup (X k) ℂ) :
    ∃ V : ∀ k, Matrix (X k) (X k) ℂ, (∀ k, V k ∈ specialUnitaryGroup (X k) ℂ) ∧
      ∀ H : Matrix (∀ k, X k) (∀ k, X k) ℂ,
        rotated (Matrix.of fun s t => ∏ k, V k (s k) (t k)) H
          = rotated (Matrix.of fun s t => ∏ k, U k (s k) (t k)) H := by
  choose z hz hV using fun k => cluster_phase_scalar (hU k)
  refine ⟨fun k => z k • U k, hV, fun H => ?_⟩
  have h1 : (Matrix.of fun s t : ∀ k, X k => ∏ k, (z k • U k) (s k) (t k))
      = (∏ k, z k) • Matrix.of fun s t : ∀ k, X k => ∏ k, U k (s k) (t k) := by
    ext s t
    simp only [of_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
  have h2 : star (∏ k, z k) * ∏ k, z k = 1 := by
    rw [star_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun k _ => hz k
  rw [h1]
  unfold rotated
  rw [conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul,
    mul_comm, h2, one_smul]

/-- Entries that change exactly the states of two clusters belong to one pair of clusters only. -/
theorem cluster_pair_unique {κ : Type*} {X : κ → Type*} {s t : ∀ k, X k} {a b c d : κ}
    (hab : a ≠ b) (hcd : c ≠ d) (h1 : ∀ k, s k ≠ t k ↔ k = a ∨ k = b)
    (h2 : ∀ k, s k ≠ t k ↔ k = c ∨ k = d) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have ha := (h2 a).1 ((h1 a).2 (Or.inl rfl))
  have hb := (h2 b).1 ((h1 b).2 (Or.inr rfl))
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact absurd rfl hab
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact absurd rfl hab

end Phases

section Entangled

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- A one-site operator acts on a state by a sum over the two values at this site. -/
theorem onSite_mulVec_update (a : A) (x : Matrix (Fin 2) (Fin 2) ℂ) (ψ : Config A → ℂ)
    (s : Config A) :
    (onSite a x *ᵥ ψ) s = ∑ c, x (s a) c * ψ (Function.update s a c) := by
  unfold mulVec dotProduct
  have h1 : ∀ t : Config A, onSite a x s t * ψ t
      = ∑ c, if t = Function.update s a c then x (s a) c * ψ (Function.update s a c) else 0 := by
    intro t
    rw [onSite_apply]
    by_cases h : ∀ k, k ≠ a → s k = t k
    · have h2 : t = Function.update s a (t a) := by
        funext k
        by_cases hk : k = a
        · subst hk
          rw [Function.update_self]
        · rw [Function.update_of_ne hk, h k hk]
      rw [ite_eq_left h, Finset.sum_eq_single (t a)]
      · rw [ite_eq_left h2, ← h2]
      · intro c _ hc
        refine ite_eq_right fun h3 => hc ?_
        rw [h3, Function.update_self]
      · simp
    · rw [ite_eq_right h, zero_mul, Finset.sum_eq_zero]
      intro c _
      refine ite_eq_right fun h3 => h fun k hk => ?_
      rw [h3, Function.update_of_ne hk]
  simp only [h1]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => by simp

/-- If the Bloch vector of site `a` in a rotated basis state has length one, then this state is a
product of a state of the site `a` and a state of the other sites. So the length is less than one
whenever the state entangles the site with the rest of the cluster. -/
theorem bloch_eq_one_product {U : Op A} (hU : U ∈ unitaryGroup (Config A) ℂ) (a : A)
    (α : Config A) (h : ∑ μ, bloch U a α μ ^ 2 = 1) :
    ∃ (φ : Fin 2 → ℂ) (χ : Config A → ℂ), (∀ s c, χ (Function.update s a c) = χ s) ∧
      ∀ s, U s α = φ (s a) * χ s := by
  obtain ⟨r, hr⟩ : ∃ r, r = bloch U a α := ⟨_, rfl⟩
  rw [← hr] at h
  obtain ⟨X, hX⟩ : ∃ X, X = ∑ μ, (r μ : ℂ) • rotatedPauli U a μ := ⟨_, rfl⟩
  have h1 : X * X = 1 := by
    rw [hX]
    exact combination_sq hU a h
  have h2 : X.IsHermitian := by
    rw [hX]
    exact combination_isHermitian U a r
  have h3 : X α α = 1 := by
    rw [hX, Matrix.sum_apply]
    simp only [Matrix.smul_apply, rotatedPauli_diag, ← hr, smul_eq_mul]
    have h4 : ∑ μ, (r μ : ℂ) * (r μ : ℂ) = ((∑ μ, r μ ^ 2 : ℝ) : ℂ) := by
      push_cast
      exact Finset.sum_congr rfl fun μ _ => (sq _).symm
    rw [h4, h, Complex.ofReal_one]
  have h4 : ∀ β, X β α = if β = α then 1 else 0 := by
    have h5 := congrFun (congrFun h1 α) α
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h5
    have h6 : ∑ β, ‖X β α‖ ^ 2 = 1 := by
      have h7 : ((∑ β, ‖X β α‖ ^ 2 : ℝ) : ℂ) = 1 := by
        rw [← h5]
        push_cast
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [← h2.apply α β, Complex.star_def, Complex.conj_mul']
      exact_mod_cast h7
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ α), h3, norm_one, one_pow, add_eq_left,
      Finset.sum_eq_zero_iff_of_nonneg fun β _ => sq_nonneg _] at h6
    intro β
    by_cases hβ : β = α
    · rw [hβ, h3, ite_eq_left rfl]
    · rw [ite_eq_right hβ]
      simpa using h6 β (Finset.mem_erase.2 ⟨hβ, Finset.mem_univ β⟩)
  obtain ⟨x, hx⟩ : ∃ x : Matrix (Fin 2) (Fin 2) ℂ, x = ∑ μ, (r μ : ℂ) • pauli μ := ⟨_, rfl⟩
  have h5 : X = rotated U (onSite a x) := by
    rw [hX, hx]
    change _ = rotated U (onSiteLin a _)
    simp only [map_sum, map_smul, rotated_sum, rotated_smul]
    rfl
  have h6 : onSite a x * U = U * X := by
    rw [h5]
    unfold rotated
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, show U * Uᴴ = 1 from mem_unitaryGroup_iff.1 hU,
      Matrix.one_mul]
  have h7 : ∀ s, ∑ c, x (s a) c * U (Function.update s a c) α = U s α := fun s => by
    have h8 := congrFun (congrFun h6 s) α
    rw [Matrix.mul_apply, Matrix.mul_apply] at h8
    simp only [h4, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      at h8
    rw [← h8]
    exact (onSite_mulVec_update a x (fun t => U t α) s).symm
  have x00 : x 0 0 = r 2 := by rw [hx]; simp [Fin.sum_univ_three, pauli]
  have x11 : x 1 1 = -(r 2 : ℂ) := by rw [hx]; simp [Fin.sum_univ_three, pauli]
  have x10 : x 1 0 = r 0 + r 1 * Complex.I := by rw [hx]; simp [Fin.sum_univ_three, pauli]
  have hs : ∀ s : Config A, ∀ c, U (Function.update s a c) α
      = x c 0 * U (Function.update s a 0) α + x c 1 * U (Function.update s a 1) α := by
    intro s c
    have h8 := h7 (Function.update s a c)
    rw [Fin.sum_univ_two, Function.update_self, Function.update_idem, Function.update_idem] at h8
    exact h8.symm
  have hself : ∀ s : Config A, U s α = U (Function.update s a (s a)) α := fun s => by
    rw [Function.update_eq_self]
  by_cases hz : r 2 = -1
  · refine ⟨![0, 1], fun s => U (Function.update s a 1) α, fun s c => by
      simp only [Function.update_idem], fun s => ?_⟩
    have hz0 : U (Function.update s a 0) α = 0 := by
      have h01 : x 0 1 = 0 := by
        have h8 : r 0 ^ 2 + r 1 ^ 2 = 0 := by
          rw [Fin.sum_univ_three, hz] at h
          linarith
        have h9 : r 0 = 0 := by nlinarith [sq_nonneg (r 0), sq_nonneg (r 1)]
        have h10 : r 1 = 0 := by nlinarith [sq_nonneg (r 0), sq_nonneg (r 1)]
        rw [hx]
        simp [Fin.sum_univ_three, pauli, h9, h10]
      have h8 := hs s 0
      rw [x00, h01, hz] at h8
      push_cast at h8
      linear_combination h8 / 2
    rw [hself s]
    generalize s a = c
    fin_cases c
    · simpa using hz0
    · simp
  · have hz' : (1 + r 2 : ℂ) ≠ 0 := by
      intro h8
      apply hz
      have h9 : ((1 + r 2 : ℝ) : ℂ) = 0 := by push_cast; exact h8
      linarith [Complex.ofReal_eq_zero.1 h9]
    refine ⟨![1, x 1 0 / (1 + r 2)], fun s => U (Function.update s a 0) α, fun s c => by
      simp only [Function.update_idem], fun s => ?_⟩
    have h8 := hs s 1
    rw [x11] at h8
    rw [hself s]
    generalize s a = c
    fin_cases c
    · simp
    · simp only [Fin.mk_one, cons_val_one, cons_val_fin_one]
      field_simp
      linear_combination h8

/-- The reduced Bloch vector has length less than one whenever the state entangles the site `a` with
the other sites of the cluster. -/
theorem bloch_lt_one {U : Op A} (hU : U ∈ unitaryGroup (Config A) ℂ) (a : A) (α : Config A)
    (h : ¬∃ (φ : Fin 2 → ℂ) (χ : Config A → ℂ), (∀ s c, χ (Function.update s a c) = χ s) ∧
      ∀ s, U s α = φ (s a) * χ s) : ∑ μ, bloch U a α μ ^ 2 < 1 :=
  lt_of_le_of_ne (bloch_sq_le hU a α) fun e => h (bloch_eq_one_product hU a α e)

end Entangled

section Unsymmetric

/-- The diagonal phase `diag (1, i)` of one spin. -/
def quarterPhase : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, Complex.I]

theorem quarterPhase_unitary : quarterPhaseᴴ * quarterPhase = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [quarterPhase, Matrix.mul_apply, Fin.sum_univ_two]

theorem onSite_commute {A : Type*} [Fintype A] [DecidableEq A] {a b : A} (hab : a ≠ b)
    (x y : Matrix (Fin 2) (Fin 2) ℂ) : onSite a x * onSite b y = onSite b y * onSite a x := by
  unfold onSite
  rw [tensor_mul, tensor_mul]
  congr 1
  funext k
  by_cases h1 : k = a
  · subst h1
    simp [Pi.mulSingle_eq_of_ne hab]
  · simp [Pi.mulSingle_eq_of_ne h1]

theorem onSite_conjTranspose {A : Type*} [Fintype A] [DecidableEq A] (a : A)
    (x : Matrix (Fin 2) (Fin 2) ℂ) : (onSite a x)ᴴ = onSite a xᴴ := by
  unfold onSite
  rw [tensor_conjTranspose]
  congr 1
  funext k
  by_cases h1 : k = a
  · subst h1
    simp
  · simp [Pi.mulSingle_eq_of_ne h1]

/-- The Fourier basis of two spins, followed by a rotation of the second spin about the `z` axis. -/
noncomputable def turnedBasis : Op (Fin 2) := onSite 1 quarterPhase * dftBasis

theorem turnedBasis_unitary : turnedBasis ∈ unitaryGroup (Config (Fin 2)) ℂ := by
  refine mul_mem (mem_unitaryGroup_iff'.2 ?_) dftBasis_unitary
  change (onSite 1 quarterPhase)ᴴ * onSite 1 quarterPhase = 1
  rw [onSite_conjTranspose, onSite_mul_same, quarterPhase_unitary, onSite_one]

theorem rotated_turnedBasis (H : Op (Fin 2)) : rotated turnedBasis H
    = rotated dftBasis (onSite 1 quarterPhaseᴴ * H * onSite 1 quarterPhase) := by
  unfold rotated turnedBasis
  rw [conjTranspose_mul, onSite_conjTranspose]
  simp only [Matrix.mul_assoc]

theorem turned_bloch_zero (α : Config (Fin 2)) (μ : Fin 3) :
    bloch turnedBasis 0 α μ = bloch dftBasis 0 α μ := by
  unfold bloch
  rw [rotated_turnedBasis, onSite_commute (by decide : (1 : Fin 2) ≠ 0), Matrix.mul_assoc,
    onSite_mul_same, quarterPhase_unitary, onSite_one, Matrix.mul_one]

theorem turned_bloch_one (α : Config (Fin 2)) :
    bloch turnedBasis 1 α 0 = -bloch dftBasis 1 α 1 ∧
      bloch turnedBasis 1 α 1 = bloch dftBasis 1 α 0 := by
  have h1 : quarterPhaseᴴ * pauli 0 * quarterPhase = (-1 : ℂ) • pauli 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [quarterPhase, pauli, Matrix.mul_apply, Fin.sum_univ_two]
  have h2 : quarterPhaseᴴ * pauli 1 * quarterPhase = pauli 0 := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [quarterPhase, pauli, Matrix.mul_apply, Fin.sum_univ_two]
  unfold bloch
  rw [rotated_turnedBasis, rotated_turnedBasis, onSite_mul_same, onSite_mul_same,
    onSite_mul_same, onSite_mul_same, h1, h2]
  refine ⟨?_, rfl⟩
  change (rotated dftBasis (onSiteLin 1 ((-1 : ℂ) • pauli 1)) α α).re = _
  rw [map_smul, rotated_smul, Matrix.smul_apply]
  change ((-1 : ℂ) • rotated dftBasis (onSite 1 (pauli 1)) α α).re = _
  simp

/-- The blocks of the Bloch--Gram matrix for two different sites are not symmetric in general. -/
theorem gram_not_symmetric : ∃ U ∈ unitaryGroup (Config (Fin 2)) ℂ,
    (gram U 0 1)ᵀ ≠ gram U 0 1 := by
  refine ⟨turnedBasis, turnedBasis_unitary, fun h => ?_⟩
  have h1 := congrFun (congrFun h 0) 1
  have h2 : gram turnedBasis 0 1 0 1 = gram dftBasis 0 1 0 0 := by
    unfold gram
    simp only [turned_bloch_zero, (turned_bloch_one _).2]
  have h3 : gram turnedBasis 0 1 1 0 = -gram dftBasis 0 1 1 1 := by
    unfold gram
    simp only [turned_bloch_zero, (turned_bloch_one _).1, mul_neg, Finset.sum_neg_distrib]
  rw [transpose_apply, h2, h3, dft_gram] at h1
  norm_num [diagonal] at h1

end Unsymmetric

/-- The first singular value of a real matrix is its operator norm. -/
theorem singularValue_zero_eq_norm {m : ℕ} (K : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    singularValue K 0 = ‖toEuclideanCLM (n := Fin (m + 1)) (𝕜 := ℝ) K‖ := by
  have h0 : ∀ v, toEuclideanCLM (n := Fin (m + 1)) (𝕜 := ℝ) K v = toEuclideanLin K v :=
    fun v => rfl
  apply le_antisymm
  · have h1 := (toEuclideanCLM (n := Fin (m + 1)) (𝕜 := ℝ) K).le_opNorm (rightBasis K 0)
    rwa [h0, norm_rightBasis, (rightBasis K).norm_eq_one, mul_one] at h1
  · refine ContinuousLinearMap.opNorm_le_bound _ (singularValue_nonneg K 0) fun v => ?_
    rw [h0]
    refine le_of_sq_le_sq ?_ (mul_nonneg (singularValue_nonneg K 0) (norm_nonneg v))
    rw [norm_sq_apply, mul_pow, norm_sq_eq_repr K v, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact pow_le_pow_left₀ (singularValue_nonneg K _) (singularValue_antitone K (Nat.zero_le _)) 2

end SignFloor
