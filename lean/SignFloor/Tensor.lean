/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SignFloor.Defs

/-!
# Tensor products of site matrices and the action of single-site rotations
-/

@[expose] public section

open Matrix

namespace SignFloor

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem tensor_mul (a b : V → Matrix (Fin 2) (Fin 2) ℂ) :
    tensor a * tensor b = tensor fun i => a i * b i := by
  ext s t
  simp only [Matrix.mul_apply, tensor]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact Finset.sum_congr rfl fun x _ => Finset.prod_mul_distrib.symm

omit [DecidableEq V] in
theorem tensor_one : tensor (fun _ : V => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  ext s t
  simp only [tensor, Matrix.one_apply, Finset.prod_ite_zero, Finset.prod_const_one, funext_iff,
    Finset.mem_univ, true_implies]

omit [DecidableEq V] in
theorem tensor_conjTranspose (a : V → Matrix (Fin 2) (Fin 2) ℂ) :
    (tensor a)ᴴ = tensor fun i => (a i)ᴴ := by
  ext s t
  simp [tensor, Matrix.conjTranspose_apply]

theorem onSite_apply (i : V) (a : Matrix (Fin 2) (Fin 2) ℂ) (s t : Config V) :
    onSite i a s t = if ∀ k, k ≠ i → s k = t k then a (s i) (t i) else 0 := by
  unfold onSite tensor
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Pi.mulSingle_eq_same]
  have h : ∀ k ∈ Finset.univ.erase i,
      (Pi.mulSingle i a : V → Matrix (Fin 2) (Fin 2) ℂ) k (s k) (t k)
        = if s k = t k then 1 else 0 := by
    intro k hk
    rw [Pi.mulSingle_eq_of_ne (Finset.ne_of_mem_erase hk), Matrix.one_apply]
  rw [Finset.prod_congr rfl h, Finset.prod_ite_zero]
  simp

theorem onSite_mul_onSite {i j : V} (hij : i ≠ j) (a b : Matrix (Fin 2) (Fin 2) ℂ)
    (s t : Config V) :
    (onSite i a * onSite j b) s t =
      if ∀ k, k ≠ i → k ≠ j → s k = t k then a (s i) (t i) * b (s j) (t j) else 0 := by
  unfold onSite
  rw [tensor_mul]
  unfold tensor
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ hj]
  have h : ∀ k ∈ (Finset.univ.erase i).erase j,
      ((Pi.mulSingle i a : V → Matrix (Fin 2) (Fin 2) ℂ) k
        * (Pi.mulSingle j b : V → Matrix (Fin 2) (Fin 2) ℂ) k) (s k) (t k)
        = if s k = t k then 1 else 0 := by
    intro k hk
    have hk1 := Finset.ne_of_mem_erase hk
    have hk2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
    rw [Pi.mulSingle_eq_of_ne hk1, Pi.mulSingle_eq_of_ne hk2, one_mul, Matrix.one_apply]
  rw [Finset.prod_congr rfl h, Finset.prod_ite_zero]
  beta_reduce
  rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same,
    Pi.mulSingle_eq_of_ne hij, Pi.mulSingle_eq_of_ne hij.symm, mul_one, one_mul]
  by_cases hc : ∀ k, k ≠ i → k ≠ j → s k = t k
  · rw [ite_eq_left hc, ite_eq_left (by simpa using fun k h1 h2 => hc k h2 h1)]
    simp
  · rw [ite_eq_right hc, ite_eq_right (fun h => hc fun k h1 h2 => h k (by simp [h1, h2]))]
    simp

/-- `onSite i` as a linear map. -/
def onSiteLin (i : V) : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Op V where
  toFun := onSite i
  map_add' a b := by
    ext s t
    simp only [onSite_apply, Matrix.add_apply]
    split_ifs <;> simp
  map_smul' c a := by
    ext s t
    simp only [onSite_apply, Matrix.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

theorem siteRotation_unitary (u : V → specialUnitaryGroup (Fin 2) ℂ) :
    siteRotation u ∈ unitaryGroup (Config V) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, siteRotation, tensor_conjTranspose,
    tensor_mul, ← tensor_one]
  congr 1
  funext i
  exact mem_unitaryGroup_iff'.1 (u i).2.1

theorem rotated_onSite (u : V → specialUnitaryGroup (Fin 2) ℂ) (i : V)
    (a : Matrix (Fin 2) (Fin 2) ℂ) :
    rotated (siteRotation u) (onSite i a) = onSite i ((u i).1ᴴ * a * (u i).1) := by
  unfold rotated onSite siteRotation
  rw [tensor_conjTranspose, tensor_mul, tensor_mul]
  congr 1
  funext k
  by_cases hk : k = i
  · subst hk
    simp
  · rw [Pi.mulSingle_eq_of_ne hk, Pi.mulSingle_eq_of_ne hk, mul_one]
    exact mem_unitaryGroup_iff'.1 (u k).2.1

/-- An element of `SU(2)` in terms of its first column. -/
theorem su2_form (u : specialUnitaryGroup (Fin 2) ℂ) :
    ∃ a1 a2 b1 b2 : ℝ, a1 ^ 2 + a2 ^ 2 + b1 ^ 2 + b2 ^ 2 = 1 ∧
      u.1 = !![(⟨a1, a2⟩ : ℂ), ⟨-b1, b2⟩; ⟨b1, b2⟩, ⟨a1, -a2⟩] := by
  obtain ⟨u, hu⟩ := u
  obtain ⟨h1, h2⟩ := mem_specialUnitaryGroup_iff.1 hu
  have h3 : star u = adjugate u := by
    calc star u = (adjugate u * u) * star u := by rw [adjugate_mul, h2, one_smul, one_mul]
      _ = adjugate u := by rw [mul_assoc, mem_unitaryGroup_iff.1 h1, mul_one]
  rw [adjugate_fin_two] at h3
  have e00 := congrFun (congrFun h3 0) 0
  have e10 := congrFun (congrFun h3 1) 0
  simp only [star_apply, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
    at e00 e10
  rw [det_fin_two, ← e00] at h2
  have e01 : u 0 1 = -star (u 1 0) := by rw [← star_star (u 0 1), e10, star_neg]
  rw [e01] at h2
  refine ⟨(u 0 0).re, (u 0 0).im, (u 1 0).re, (u 1 0).im, ?_, ?_⟩
  · have := congrArg Complex.re h2
    simp at this
    linarith
  · ext i j
    fin_cases i <;> fin_cases j
    · simp
    · simp only [Fin.zero_eta, Fin.mk_one, e01]
      apply Complex.ext <;> simp
    · simp
    · simp only [Fin.mk_one, ← e00]
      apply Complex.ext <;> simp

/-- The adjoint action of `SU(2)` on the Pauli matrices. -/
theorem conj_pauli (u : specialUnitaryGroup (Fin 2) ℂ) (μ : Fin 3) :
    u.1ᴴ * pauli μ * u.1 = ∑ α, (adjointRotation u.1 μ α : ℂ) • pauli α := by
  obtain ⟨a1, a2, b1, b2, h, hu⟩ := su2_form u
  rw [Fin.sum_univ_three]
  unfold adjointRotation
  rw [hu]
  fin_cases μ <;> ext i j <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [pauli, Matrix.mul_apply, Fin.sum_univ_two, trace_fin_two] <;> ring

end SignFloor
