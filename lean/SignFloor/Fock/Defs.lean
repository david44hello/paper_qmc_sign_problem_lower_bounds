/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SignFloor.Tensor
public import SignFloor.Conjugation

/-!
# Fermions on finitely many modes

A basis state of the Fock space is an occupation `s : ι → Fin 2` of a linearly ordered finite set of
modes. The annihilation operators are given by the Jordan--Wigner construction.
-/

@[expose] public section

open Matrix

namespace SignFloor

noncomputable section

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- The second quantization `∑ A_{pq} c_p† c_q` of a one-particle matrix. -/
def quadratic (A : Matrix ι ι ℂ) : Op ι := ∑ p, ∑ q, A p q • (create p * annihilate q)

/-- The basis state without particles. -/
def vacuum : Config ι → ℂ := Pi.single (fun _ => 0) 1

end

section Relations

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

theorem create_eq (i : ι) : create i
    = tensor fun j => if j < i then pauli 2 else if j = i then lowerᴴ else 1 := by
  unfold create annihilate
  rw [tensor_conjTranspose]
  congr 1
  funext j
  split_ifs
  · exact pauli_isHermitian 2
  · rfl
  · simp

theorem pauli_z_sq : pauli 2 * pauli 2 = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauli_z_lower : pauli 2 * lower = lower := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [pauli, lower, Matrix.mul_apply, Fin.sum_univ_two]

theorem lower_pauli_z : lower * pauli 2 = -lower := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [pauli, lower, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauli_z_raise : pauli 2 * lowerᴴ = -lowerᴴ := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [pauli, lower, Matrix.mul_apply, Fin.sum_univ_two]

theorem raise_pauli_z : lowerᴴ * pauli 2 = lowerᴴ := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [pauli, lower, Matrix.mul_apply, Fin.sum_univ_two]

theorem lower_sq : lower * lower = 0 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [lower, Matrix.mul_apply, Fin.sum_univ_two]

theorem lower_raise : lower * lowerᴴ + lowerᴴ * lower = 1 := by
  ext a b
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [conjTranspose_apply]
  fin_cases a <;> fin_cases b <;> simp [lower]

/-- A sign in one factor of a tensor product is a sign of the product. -/
theorem tensor_neg {a b : ι → Matrix (Fin 2) (Fin 2) ℂ} (i : ι) (hi : a i = -b i)
    (h : ∀ j, j ≠ i → a j = b j) : tensor a = -tensor b := by
  ext s t
  rw [Matrix.neg_apply]
  unfold tensor
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => b j (s j) (t j)) (Finset.mem_univ i), hi,
    Matrix.neg_apply, neg_mul]
  congr 2
  exact Finset.prod_congr rfl fun j hj => by rw [h j (Finset.ne_of_mem_erase hj)]

theorem tensor_zero {a : ι → Matrix (Fin 2) (Fin 2) ℂ} (i : ι) (hi : a i = 0) : tensor a = 0 := by
  ext s t
  unfold tensor
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi]; rfl)]
  rfl

theorem tensor_add {a b c : ι → Matrix (Fin 2) (Fin 2) ℂ} (i : ι) (hi : c i = a i + b i)
    (ha : ∀ j, j ≠ i → a j = c j) (hb : ∀ j, j ≠ i → b j = c j) :
    tensor a + tensor b = tensor c := by
  ext s t
  rw [Matrix.add_apply]
  unfold tensor
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => b j (s j) (t j)) (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => c j (s j) (t j)) (Finset.mem_univ i), hi,
    Matrix.add_apply, add_mul]
  congr 2
  · exact Finset.prod_congr rfl fun j hj => by rw [ha j (Finset.ne_of_mem_erase hj)]
  · exact Finset.prod_congr rfl fun j hj => by rw [hb j (Finset.ne_of_mem_erase hj)]

theorem annihilate_anticomm_lt {i j : ι} (h : i < j) :
    annihilate i * annihilate j = -(annihilate j * annihilate i) := by
  unfold annihilate
  rw [tensor_mul, tensor_mul]
  refine tensor_neg i ?_ fun k hk => ?_
  · simp [h, lower_pauli_z, pauli_z_lower]
  · rcases lt_trichotomy k i with h1 | h1 | h1
    · simp [h1, h1.trans h]
    · exact absurd h1 hk
    · simp [h1.not_gt, h1.ne']

/-- The annihilation operators anticommute. -/
theorem annihilate_anticomm (i j : ι) :
    annihilate i * annihilate j + annihilate j * annihilate i = 0 := by
  rcases lt_trichotomy i j with h | h | h
  · rw [annihilate_anticomm_lt h, neg_add_cancel]
  · subst h
    have h1 : annihilate i * annihilate i = 0 := by
      unfold annihilate
      rw [tensor_mul]
      exact tensor_zero i (by simp [lower_sq])
    rw [h1, add_zero]
  · rw [annihilate_anticomm_lt h, add_neg_cancel]

theorem annihilate_create_lt {i j : ι} (h : i < j) :
    annihilate i * create j = -(create j * annihilate i) := by
  rw [create_eq]
  unfold annihilate
  rw [tensor_mul, tensor_mul]
  refine tensor_neg i ?_ fun k hk => ?_
  · simp [h, lower_pauli_z, pauli_z_lower]
  · rcases lt_trichotomy k i with h1 | h1 | h1
    · simp [h1, h1.trans h]
    · exact absurd h1 hk
    · simp [h1.not_gt, h1.ne']

/-- The canonical anticommutation relations between annihilation and creation operators. -/
theorem annihilate_create (i j : ι) :
    annihilate i * create j + create j * annihilate i = if i = j then 1 else 0 := by
  rcases lt_trichotomy i j with h | h | h
  · rw [annihilate_create_lt h, neg_add_cancel, ite_eq_right h.ne]
  · subst h
    rw [ite_eq_left rfl, create_eq]
    unfold annihilate
    rw [tensor_mul, tensor_mul, ← tensor_one]
    refine tensor_add i ?_ (fun j hj => ?_) fun j hj => ?_
    · simp [lower_raise]
    · by_cases h1 : j < i <;> simp [h1, hj, pauli_z_sq]
    · by_cases h1 : j < i <;> simp [h1, hj, pauli_z_sq]
  · have h1 := congrArg conjTranspose (annihilate_create_lt h)
    rw [conjTranspose_mul, conjTranspose_neg, conjTranspose_mul] at h1
    unfold create at h1 ⊢
    rw [conjTranspose_conjTranspose] at h1
    rw [h1, neg_add_cancel, ite_eq_right h.ne']

/-- The number operator is diagonal and counts the particle in mode `i`. -/
theorem number_eq (i : ι) : number i = diagonal fun s : Config ι => ((s i : ℕ) : ℂ) := by
  have h1 : number i = onSite i !![0, 0; 0, 1] := by
    unfold number onSite
    rw [create_eq]
    unfold annihilate
    rw [tensor_mul]
    congr 1
    funext j
    rcases lt_trichotomy j i with h | h | h
    · simp [h, h.ne, pauli_z_sq]
    · subst h
      simp only [lt_irrefl, if_false, if_true, Pi.mulSingle_eq_same]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [lower, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [h.not_gt, h.ne']
  rw [h1]
  ext s t
  rw [onSite_apply, diagonal_apply]
  by_cases h : s = t
  · subst h
    rw [ite_eq_left (fun _ _ => rfl), ite_eq_left rfl]
    generalize s i = x
    fin_cases x <;> simp
  · rw [ite_eq_right h]
    split_ifs with h2
    · have h3 : s i ≠ t i := fun h4 => h (funext fun k => by
        by_cases hk : k = i
        · rw [hk, h4]
        · exact h2 k hk)
      generalize s i = x at h3 ⊢
      generalize t i = y at h3 ⊢
      fin_cases x <;> fin_cases y <;> simp at h3 ⊢
    · rfl

end Relations

end SignFloor
