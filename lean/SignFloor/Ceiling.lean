/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SignFloor.Rotation
public import SignFloor.TwoFlip

/-!
# The ceiling on the ground energy of the comparison matrix
-/

@[expose] public section

open Matrix

namespace SignFloor

variable {V : Type*} [Fintype V] [DecidableEq V]

section Hermitian

theorem comparison_isHermitian {n : Type*} [DecidableEq n] {H : Matrix n n ℂ}
    (hH : H.IsHermitian) : (comparison H).IsHermitian := by
  ext a b
  rw [conjTranspose_apply]
  unfold comparison
  by_cases h : a = b
  · subst h
    simpa using hH.apply a a
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), ← hH.apply a b, norm_star]
    simp

theorem rotated_isHermitian {n : Type*} [Fintype n] (U : Matrix n n ℂ) {H : Matrix n n ℂ}
    (hH : H.IsHermitian) : (rotated U H).IsHermitian :=
  isHermitian_conjTranspose_mul_mul U hH

theorem pauli_isHermitian (μ : Fin 3) : (pauli μ).IsHermitian := by
  ext a b
  fin_cases μ <;> fin_cases a <;> fin_cases b <;> simp [pauli]

theorem onSite_isHermitian (i : V) {a : Matrix (Fin 2) (Fin 2) ℂ} (ha : a.IsHermitian) :
    (onSite i a).IsHermitian := by
  unfold onSite
  rw [Matrix.IsHermitian, tensor_conjTranspose]
  congr 1
  funext k
  by_cases hk : k = i
  · subst hk
    simpa using ha.eq
  · simp [Pi.mulSingle_eq_of_ne hk]

theorem spin_isHermitian (i : V) (μ : Fin 3) : (spin i μ).IsHermitian := by
  unfold spin Matrix.IsHermitian
  rw [conjTranspose_smul, onSite_isHermitian i (pauli_isHermitian μ)]
  simp

theorem spin_mul_comm {i j : V} (hij : i ≠ j) (μ ν : Fin 3) :
    spin i μ * spin j ν = spin j ν * spin i μ := by
  unfold spin
  rw [smul_mul_smul_comm, smul_mul_smul_comm]
  congr 1
  ext s t
  rw [onSite_mul_onSite hij, onSite_mul_onSite hij.symm, mul_comm (pauli μ _ _)]
  exact if_congr ⟨fun h k h1 h2 => h k h2 h1, fun h k h1 h2 => h k h2 h1⟩ rfl rfl

theorem bond_isHermitian {i j : V} (hij : i ≠ j) (J : Matrix (Fin 3) (Fin 3) ℝ) :
    (bond i j J).IsHermitian := by
  unfold bond Matrix.IsHermitian
  simp only [conjTranspose_sum, conjTranspose_smul, conjTranspose_mul,
    (spin_isHermitian _ _).eq]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  rw [spin_mul_comm hij]
  simp

theorem zeeman_isHermitian (B : V → Fin 3 → ℝ) : (zeeman B).IsHermitian := by
  unfold zeeman Matrix.IsHermitian
  simp only [conjTranspose_sum, conjTranspose_smul, (spin_isHermitian _ _).eq]
  simp

theorem hamiltonian_isHermitian (M : SpinModel V) : M.hamiltonian.IsHermitian := by
  unfold SpinModel.hamiltonian
  refine IsHermitian.add ?_ (zeeman_isHermitian _)
  unfold Matrix.IsHermitian
  rw [conjTranspose_sum]
  exact Finset.sum_congr rfl fun e he => bond_isHermitian (M.loopless e he) _

end Hermitian

section Trace

theorem trace_tensor (a : V → Matrix (Fin 2) (Fin 2) ℂ) :
    trace (tensor a) = ∏ i, trace (a i) := by
  unfold trace tensor
  simp only [diag_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  rfl

theorem trace_pauli (μ : Fin 3) : trace (pauli μ) = 0 := by
  fin_cases μ <;> simp [pauli, trace_fin_two]

theorem trace_onSite_pauli (i : V) (μ : Fin 3) : trace (onSite i (pauli μ)) = 0 := by
  unfold onSite
  rw [trace_tensor]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [trace_pauli])

theorem trace_onSite_mul {i j : V} (hij : i ≠ j) (μ ν : Fin 3) :
    trace (onSite i (pauli μ) * onSite j (pauli ν)) = 0 := by
  unfold onSite
  rw [tensor_mul, trace_tensor]
  exact Finset.prod_eq_zero (Finset.mem_univ i)
    (by simp [Pi.mulSingle_eq_of_ne hij, trace_pauli])

theorem trace_hamiltonian (M : SpinModel V) : trace M.hamiltonian = 0 := by
  unfold SpinModel.hamiltonian zeeman bond spin
  simp only [trace_add, trace_sum, trace_smul, smul_mul_smul_comm, trace_onSite_pauli,
    smul_zero, Finset.sum_const_zero, add_zero]
  refine Finset.sum_eq_zero fun e he => Finset.sum_eq_zero fun μ _ =>
    Finset.sum_eq_zero fun ν _ => ?_
  rw [trace_onSite_mul (M.loopless e he)]
  simp

end Trace

section Count

/-- Flipping one spin, as a permutation of the basis states. -/
def flipOne (j : V) : Equiv.Perm (Config V) :=
  Function.Involutive.toPerm (fun s => Function.update s j (s j + 1)) (by
    intro s
    simp only [Function.update_self, Function.update_idem]
    have h : s j + 1 + 1 = s j := by generalize s j = x; fin_cases x <;> rfl
    rw [h, Function.update_eq_self])

/-- Half of the basis states have equal spins at `i` and `j`. -/
theorem sum_equal_or_opposite {i j : V} (hij : i ≠ j) (x y : ℝ) :
    ∑ s : Config V, (if s i = s j then x else y) = 2 ^ Fintype.card V * ((x + y) / 2) := by
  have h1 := Equiv.sum_comp (flipOne j) fun s : Config V => if s i = s j then x else y
  have h2 : ∀ s : Config V, (if flipOne j s i = flipOne j s j then x else y)
      = if s i = s j then y else x := by
    intro s
    have e1 : flipOne j s i = s i := Function.update_of_ne hij _ _
    have e2 : flipOne j s j = s j + 1 := Function.update_self _ _ _
    rw [e1, e2]
    generalize s i = p
    generalize s j = q
    fin_cases p <;> fin_cases q <;> simp
  simp only [h2] at h1
  have h3 : ∑ s : Config V, ((if s i = s j then x else y) + if s i = s j then y else x)
      = 2 ^ Fintype.card V * (x + y) := by
    rw [Finset.sum_congr rfl (g := fun _ => x + y) fun s _ => by split_ifs <;> ring]
    simp
    ring
  rw [Finset.sum_add_distrib, h1] at h3
  linarith

omit [Fintype V] in
theorem flipPair_injOn (M : SpinModel V) (s : Config V) :
    Set.InjOn (fun e : V × V => flipPair e.1 e.2 s) M.edges := by
  intro e he f hf h
  have key : ∀ k, (k = e.1 ∨ k = e.2) ↔ (k = f.1 ∨ k = f.2) := fun k => by
    rw [← flipPair_ne_iff e.1 e.2 s k, ← flipPair_ne_iff f.1 f.2 s k]
    exact not_congr (by rw [show flipPair e.1 e.2 s = flipPair f.1 f.2 s from h])
  have h1 := (key e.1).1 (Or.inl rfl)
  have h2 := (key e.2).1 (Or.inr rfl)
  have hne := M.loopless e he
  have hs := M.simple f hf
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact absurd (h1.trans h2.symm) hne
  · exact Prod.ext h1 h2
  · exact absurd (show (f.2, f.1) ∈ M.edges by rw [← h1, ← h2]; exact he) hs
  · exact absurd (h1.trans h2.symm) hne

omit [Fintype V] in
theorem flipPair_ne (i j : V) (s : Config V) : flipPair i j s ≠ s := fun h =>
  (flipPair_ne_iff i j s i).2 (Or.inl rfl) (congrFun h i).symm

/-- The pair flips of the edges carry at least the sum of the bond floors. -/
theorem offDiagonal_sum_ge (M : SpinModel V) (c : V × V → ℝ)
    (hc : ∀ e ∈ M.edges, c e ≤ ‖flipEqual (M.J e)‖ + ‖flipOpposite (M.J e)‖) :
    2 ^ Fintype.card V * (∑ e ∈ M.edges, c e / 2)
      ≤ ∑ s, ∑ t ∈ Finset.univ.erase s, ‖M.hamiltonian s t‖ := by
  calc 2 ^ Fintype.card V * (∑ e ∈ M.edges, c e / 2)
      ≤ ∑ e ∈ M.edges, ∑ s : Config V, ‖M.hamiltonian s (flipPair e.1 e.2 s)‖ := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun e he => ?_
        rw [Finset.sum_congr rfl fun s _ => by
          rw [hamiltonian_flipPair M he s, bond_flipPair (M.loopless e he)],
          sum_equal_or_opposite (M.loopless e he)]
        have := hc e he
        gcongr
    _ = ∑ s : Config V, ∑ e ∈ M.edges, ‖M.hamiltonian s (flipPair e.1 e.2 s)‖ :=
        Finset.sum_comm
    _ ≤ _ := by
        refine Finset.sum_le_sum fun s _ => ?_
        rw [← Finset.sum_image (f := fun t => ‖M.hamiltonian s t‖) (flipPair_injOn M s)]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => norm_nonneg _
        intro t ht
        obtain ⟨e, _, rfl⟩ := Finset.mem_image.1 ht
        exact Finset.mem_erase.2 ⟨flipPair_ne _ _ _, Finset.mem_univ _⟩

end Count

/-- The uniform vector bounds the least eigenvalue of a comparison matrix. -/
theorem minEigenvalue_comparison_le {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
    (hH : H.IsHermitian) :
    minEigenvalue (comparison H) * Fintype.card n
      ≤ (trace H).re - ∑ a, ∑ b ∈ Finset.univ.erase a, ‖H a b‖ := by
  have h := minEigenvalue_le (comparison_isHermitian hH) (fun _ => 1)
  have h1 : (star (fun _ : n => (1 : ℂ)) ⬝ᵥ comparison H *ᵥ fun _ => 1)
      = ∑ a, ∑ b, comparison H a b := by
    simp [dotProduct, mulVec]
  have h2 : ∀ a, ∑ b, comparison H a b = H a a - ∑ b ∈ Finset.univ.erase a, (‖H a b‖ : ℂ) := by
    intro a
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a), sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    · simp [comparison]
    · refine Finset.sum_congr rfl fun b hb => ?_
      simp [comparison, (Finset.ne_of_mem_erase hb).symm]
  rw [h1, Finset.sum_congr rfl fun a _ => h2 a, Finset.sum_sub_distrib] at h
  simpa [trace] using h

/-- For every single-site rotation, the ground energy of the comparison matrix lies below
`-¼ ∑ₑ σ_min(Jₑ)`. -/
theorem minEigenvalue_comparison_rotated_le (M : SpinModel V)
    (u : V → specialUnitaryGroup (Fin 2) ℂ) :
    minEigenvalue (comparison (rotated (siteRotation u) M.hamiltonian))
      ≤ -(1 / 4) * ∑ e ∈ M.edges, sigmaMin (M.J e) := by
  rw [rotated_hamiltonian]
  have h1 := minEigenvalue_comparison_le (hamiltonian_isHermitian (M.rotate u))
  have h2 := offDiagonal_sum_ge (M.rotate u) (fun e => 1 / 2 * sigmaMin (M.J e)) fun e _ =>
    flip_floor (M.J e) _ _ (mem_specialOrthogonalGroup_iff.1 (adjointRotation_mem (u e.1))).1
      (mem_specialOrthogonalGroup_iff.1 (adjointRotation_mem (u e.2))).1
  rw [trace_hamiltonian, Complex.zero_re, zero_sub] at h1
  have h3 : (Fintype.card (Config V) : ℝ) = 2 ^ Fintype.card V := by simp
  rw [h3] at h1
  have h4 : (0 : ℝ) < 2 ^ Fintype.card V := by positivity
  have h5 : ∑ e ∈ (M.rotate u).edges, 1 / 2 * sigmaMin (M.J e) / 2
      = 1 / 4 * ∑ e ∈ M.edges, sigmaMin (M.J e) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring
  rw [h5] at h2
  refine le_of_mul_le_mul_right ?_ h4
  linarith

end SignFloor
