/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SignFloor.Cluster.Bases
public import SignFloor.Cluster.Exact
public import SignFloor.Paper.Example2

/-!
# Orthogonal dimers and the product of singlets
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace SignFloor

section DimerTensor

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Product states and operators of dimers are functions of the list of dimer states. -/
def dimerEquiv : Config (D × Fin 2) ≃ (D → Config (Fin 2)) := Equiv.curry D (Fin 2) (Fin 2)

theorem dimerTensor_mul (x y : D → Op (Fin 2)) :
    dimerTensor x * dimerTensor y = dimerTensor fun m => x m * y m := by
  ext s t
  simp only [Matrix.mul_apply, dimerTensor]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ, ← Equiv.sum_comp dimerEquiv]
  exact Finset.sum_congr rfl fun r _ => Finset.prod_mul_distrib.symm

omit [DecidableEq D] in
theorem dimerTensor_one : dimerTensor (fun _ : D => (1 : Op (Fin 2))) = 1 := by
  ext s t
  simp only [dimerTensor, Matrix.one_apply, Finset.prod_ite_zero, Finset.prod_const_one]
  refine if_congr ⟨fun h => ?_, fun h m _ => by rw [h]⟩ rfl rfl
  funext x
  exact congrFun (h x.1 (Finset.mem_univ _)) x.2

omit [DecidableEq D] in
theorem dimerTensor_conjTranspose (x : D → Op (Fin 2)) :
    (dimerTensor x)ᴴ = dimerTensor fun m => (x m)ᴴ := by
  ext s t
  simp [dimerTensor, Matrix.conjTranspose_apply]

theorem dimerTensor_unitary {x : D → Op (Fin 2)}
    (hx : ∀ m, x m ∈ unitaryGroup (Config (Fin 2)) ℂ) :
    dimerTensor x ∈ unitaryGroup (Config (D × Fin 2)) ℂ := by
  classical
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, dimerTensor_conjTranspose, dimerTensor_mul,
    ← dimerTensor_one]
  congr 1
  funext m
  exact mem_unitaryGroup_iff'.1 (hx m)

end DimerTensor

section Annihilation

variable {D : Type*} [Fintype D] [DecidableEq D]

omit [DecidableEq D] in
theorem singletProduct_eq : singletProduct D = fun s => stTotal D s (zeroConfig D) := by
  funext s
  unfold singletProduct stTotal dimerTensor singlet
  refine Finset.prod_congr rfl fun m _ => ?_
  congr 1
  funext i
  fin_cases i <;> rfl

theorem singletProduct_eq_mulVec :
    singletProduct D = stTotal D *ᵥ Pi.single (zeroConfig D) 1 := by
  rw [mulVec_single_one, singletProduct_eq]
  rfl

theorem stTotal_unitary : stTotal D ∈ unitaryGroup (Config (D × Fin 2)) ℂ :=
  dimerTensor_unitary fun _ => stBasis_unitary

theorem singlet_values : singlet ![0, 0] = 0 ∧ singlet ![0, 1] = ((√2 : ℝ) : ℂ)⁻¹ ∧
    singlet ![1, 0] = -((√2 : ℝ) : ℂ)⁻¹ ∧ singlet ![1, 1] = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [singlet, stBasis, pairOp, pairIndex, stMatrix]

/-- The action of an operator of one site on a vector. -/
theorem onSite_mulVec {V : Type*} [Fintype V] [DecidableEq V] (i : V)
    (x : Matrix (Fin 2) (Fin 2) ℂ) (ψ : Config V → ℂ) (s : Config V) :
    (onSite i x *ᵥ ψ) s = ∑ c, x (s i) c * ψ (Function.update s i c) := by
  have h : ∀ t, onSite i x s t * ψ t
      = if ∀ k, k ≠ i → t k = s k then x (s i) (t i) * ψ t else 0 := by
    intro t
    rw [onSite_apply]
    by_cases h1 : ∀ k, k ≠ i → s k = t k
    · rw [ite_eq_left h1, ite_eq_left fun k hk => (h1 k hk).symm]
    · rw [ite_eq_right h1, ite_eq_right fun h2 => h1 fun k hk => (h2 k hk).symm, zero_mul]
  change ∑ t, onSite i x s t * ψ t = _
  rw [Finset.sum_congr rfl fun t _ => h t, sum_fiber]
  exact Finset.sum_congr rfl fun c _ => by rw [Function.update_self]

theorem singletProduct_split (m : D) (s : Config (D × Fin 2)) : singletProduct D s
    = singlet (dimerState s m) * ∏ m' ∈ Finset.univ.erase m, singlet (dimerState s m') :=
  (Finset.mul_prod_erase Finset.univ (fun m' => singlet (dimerState s m'))
    (Finset.mem_univ m)).symm

theorem singletProduct_update (m : D) (i : Fin 2) (c : Fin 2) (s : Config (D × Fin 2)) :
    singletProduct D (Function.update s (m, i) c)
      = singlet (Function.update (dimerState s m) i c)
        * ∏ m' ∈ Finset.univ.erase m, singlet (dimerState s m') := by
  rw [singletProduct_split m]
  congr 1
  · congr 1
    funext j
    unfold dimerState
    by_cases hj : j = i
    · subst hj
      simp
    · rw [Function.update_of_ne hj, Function.update_of_ne fun h => hj (Prod.ext_iff.1 h).2]
  · refine Finset.prod_congr rfl fun m' hm' => ?_
    congr 1
    funext j
    unfold dimerState
    exact Function.update_of_ne (fun h => Finset.ne_of_mem_erase hm' (Prod.ext_iff.1 h).1) _ _

/-- The total spin of a dimer annihilates the product of singlets. -/
theorem dimerSpin_singletProduct (m : D) (μ : Fin 3) :
    dimerSpin m μ *ᵥ singletProduct D = 0 := by
  funext s
  obtain ⟨h0, h1, h2, h3⟩ := singlet_values
  unfold dimerSpin spin
  rw [add_mulVec, smul_mulVec, smul_mulVec, ← smul_add, Pi.smul_apply, Pi.add_apply,
    onSite_mulVec, onSite_mulVec]
  simp only [singletProduct_update]
  generalize ∏ m' ∈ Finset.univ.erase m, singlet (dimerState s m') = r
  have e0 : s (m, 0) = dimerState s m 0 := rfl
  have e1 : s (m, 1) = dimerState s m 1 := rfl
  rw [e0, e1]
  have u0 : ∀ p q c : Fin 2, Function.update (![p, q] : Config (Fin 2)) 0 c = ![c, q] := by decide
  have u1 : ∀ p q c : Fin 2, Function.update (![p, q] : Config (Fin 2)) 1 c = ![p, c] := by decide
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  rcases config_pair_cases (dimerState s m) with h | h | h | h <;> rw [h] <;>
    simp only [u0, u1, h0, h1, h2, h3] <;> fin_cases μ <;> simp [pauli]

/-- The product of singlets is an eigenvector of every exchange inside a dimer. -/
theorem exchange_singletProduct (m : D) :
    exchange (m, 0) (m, 1) *ᵥ singletProduct D = (-(3 / 4) : ℂ) • singletProduct D := by
  have h1 : ∀ μ, (spin (m, 0) μ * spin (m, 1) μ) *ᵥ singletProduct D
      = (-(1 / 4) : ℂ) • singletProduct D := by
    intro μ
    have h2 := dimerSpin_singletProduct m μ
    unfold dimerSpin at h2
    rw [add_mulVec] at h2
    rw [← mulVec_mulVec, eq_neg_of_add_eq_zero_right h2, mulVec_neg, mulVec_mulVec, spin_sq,
      smul_mulVec, one_mulVec, neg_smul]
  unfold exchange
  rw [sum_mulVec, Finset.sum_congr rfl fun μ _ => h1 μ, Fin.sum_univ_three]
  module

theorem dimerSpin_comm {m : D} {j : D × Fin 2} (h : j.1 ≠ m) (μ : Fin 3) :
    dimerSpin m μ * spin j μ = spin j μ * dimerSpin m μ := by
  have hs : ∀ i, (m, i) ≠ j := fun i h' => h (by rw [← h'])
  unfold dimerSpin
  rw [add_mul, mul_add, spin_mul_comm (hs 0), spin_mul_comm (hs 1)]

/-- The product of singlets is an eigenvector of the dimer Hamiltonian. -/
theorem dimerHamiltonian_singletProduct {K : Type*} [Fintype K] (Jd : ℝ) (J' : K → ℝ) (A : K → D)
    (B : K → D × Fin 2) (hB : ∀ k, (B k).1 ≠ A k) :
    dimerHamiltonian Jd J' A B *ᵥ singletProduct D
      = ((-(3 / 4) * Jd * Fintype.card D : ℝ) : ℂ) • singletProduct D := by
  unfold dimerHamiltonian
  rw [add_mulVec, smul_mulVec, sum_mulVec, sum_mulVec,
    Finset.sum_congr rfl fun m _ => exchange_singletProduct m]
  have h : ∀ k, ((J' k : ℂ) • ∑ μ, dimerSpin (A k) μ * spin (B k) μ) *ᵥ singletProduct D = 0 := by
    intro k
    rw [smul_mulVec, sum_mulVec, Finset.sum_eq_zero, smul_zero]
    intro μ _
    rw [dimerSpin_comm (hB k), ← mulVec_mulVec, dimerSpin_singletProduct, mulVec_zero]
  rw [Finset.sum_congr rfl fun k _ => h k, Finset.sum_const_zero, add_zero, Finset.sum_const,
    Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul]
  congr 1
  push_cast
  ring

end Annihilation

section Coordinates

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- If a column of a unitary matrix `U` is an eigenvector of `H`, the corresponding basis vector is
an eigenvector of `U† H U` and of its comparison matrix, with the same eigenvalue. -/
theorem comparison_basis_eigenvector {U H : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) {i : n}
    {c : ℂ} (h : H *ᵥ (U *ᵥ Pi.single i 1) = c • (U *ᵥ Pi.single i 1)) :
    rotated U H *ᵥ Pi.single i 1 = c • (Pi.single i 1 : n → ℂ) ∧
    comparison (rotated U H) *ᵥ Pi.single i 1 = c • (Pi.single i 1 : n → ℂ) := by
  have h1 : rotated U H *ᵥ Pi.single i 1 = c • (Pi.single i 1 : n → ℂ) := by
    unfold rotated
    rw [← mulVec_mulVec, ← mulVec_mulVec, h, mulVec_smul, mulVec_mulVec,
      show Uᴴ * U = 1 from mem_unitaryGroup_iff'.1 hU, one_mulVec]
  refine ⟨h1, ?_⟩
  rw [mulVec_single_one] at h1 ⊢
  funext k
  have h2 : rotated U H k i = (c • (Pi.single i 1 : n → ℂ)) k := congrFun h1 k
  change comparison (rotated U H) k i = _
  unfold comparison
  by_cases hk : k = i
  · rw [ite_eq_left hk, ← h2, hk]
  · rw [ite_eq_right hk, h2]
    simp [hk]

end Coordinates

section Hermitian

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem spin_product_isHermitian {i j : V} (hij : i ≠ j) (μ : Fin 3) :
    (spin i μ * spin j μ).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [conjTranspose_mul, (spin_isHermitian i μ).eq, (spin_isHermitian j μ).eq,
    spin_mul_comm hij.symm]

theorem exchange_isHermitian {i j : V} (hij : i ≠ j) : (exchange i j).IsHermitian := by
  unfold Matrix.IsHermitian exchange
  rw [conjTranspose_sum]
  exact Finset.sum_congr rfl fun μ _ => (spin_product_isHermitian hij μ).eq

theorem dimerHamiltonian_isHermitian {D : Type*} [Fintype D] [DecidableEq D] {K : Type*}
    [Fintype K] (Jd : ℝ) (J' : K → ℝ) (A : K → D) (B : K → D × Fin 2)
    (hB : ∀ k, (B k).1 ≠ A k) : (dimerHamiltonian Jd J' A B).IsHermitian := by
  have h1 : ∀ m : D, ((m, 0) : D × Fin 2) ≠ (m, 1) := fun m h => by
    have := (Prod.ext_iff.1 h).2
    simp at this
  have h2 : ∀ k i, ((A k, i) : D × Fin 2) ≠ B k := fun k i h => hB k (by rw [← h])
  unfold Matrix.IsHermitian dimerHamiltonian dimerSpin
  simp only [conjTranspose_add, conjTranspose_smul, conjTranspose_sum, add_mul,
    (exchange_isHermitian (h1 _)).eq, (spin_product_isHermitian (h2 _ _) _).eq]
  simp

end Hermitian

end SignFloor
