/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SignFloor.Special
public import SignFloor.Paper.Theorem2

/-!
# An example for Theorem 2 with a positive floor
-/

@[expose] public section

open Matrix Filter
open scoped ComplexOrder

namespace SignFloor

/-- `k + 1` disjoint copies of the complete graph on five sites with Heisenberg coupling one. -/
noncomputable def pentads (k : ℕ) : SpinModel (Fin (k + 1) × Fin 5) where
  edges := Finset.univ.filter fun e => e.1.1 = e.2.1 ∧ e.1.2 < e.2.2
  J _ := (1 : ℝ) • 1
  B _ _ := 0
  loopless e he h := by
    have h1 := (Finset.mem_filter.1 he).2.2
    rw [h] at h1
    exact lt_irrefl _ h1
  simple e he h := by
    have h1 := (Finset.mem_filter.1 he).2.2
    have h2 := (Finset.mem_filter.1 h).2.2
    exact lt_asymm h1 h2

section Cluster

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem pauli_sq (μ : Fin 3) : pauli μ * pauli μ = 1 := by
  ext a b
  fin_cases μ <;> fin_cases a <;> fin_cases b <;> simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]

theorem spin_sq (i : V) (μ : Fin 3) : spin i μ * spin i μ = (1 / 4 : ℂ) • 1 := by
  unfold spin onSite
  rw [smul_mul_smul_comm, tensor_mul, ← tensor_one]
  congr 1
  · norm_num
  · congr 1
    funext k
    by_cases hk : k = i
    · subst hk
      simp [pauli_sq]
    · simp [Pi.mulSingle_eq_of_ne hk]

theorem bond_heisenberg (i j : V) :
    bond i j ((1 : ℝ) • 1) = ∑ μ, spin i μ * spin j μ := by
  unfold bond
  simp [Matrix.one_apply, Fin.sum_univ_three]

theorem half_square {R : Type*} [Ring R] [Algebra ℂ R] (a : Fin 5 → R)
    (h : ∀ i, a i * a i = (1 / 4 : ℂ) • 1) (hc : ∀ i j, i ≠ j → a i * a j = a j * a i) :
    (1 / 2 : ℂ) • ((∑ i, a i) * ∑ i, a i)
      = ∑ p ∈ Finset.univ.filter (fun p : Fin 5 × Fin 5 => p.1 < p.2), a p.1 * a p.2
        + (5 / 8 : ℂ) • 1 := by
  have e2 : (Finset.univ.filter fun p : Fin 5 × Fin 5 => p.1 < p.2)
      = {(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)} := by
    decide
  have e4 : ∑ p ∈ Finset.univ.filter (fun p : Fin 5 × Fin 5 => p.1 < p.2), a p.1 * a p.2
      = a 0 * a 1 + a 0 * a 2 + a 0 * a 3 + a 0 * a 4 + a 1 * a 2 + a 1 * a 3 + a 1 * a 4
        + a 2 * a 3 + a 2 * a 4 + a 3 * a 4 := by
    rw [e2, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    abel
  rw [e4]
  simp only [Fin.sum_univ_five, add_mul, mul_add, h, hc 1 0 (by decide), hc 2 0 (by decide),
    hc 3 0 (by decide), hc 4 0 (by decide), hc 2 1 (by decide), hc 3 1 (by decide),
    hc 4 1 (by decide), hc 3 2 (by decide), hc 4 2 (by decide), hc 4 3 (by decide)]
  module

/-- The square of a total spin gives a lower bound for the complete graph on five sites. -/
theorem complete_graph_bound (x : Fin 5 → V) (hx : Function.Injective x) :
    -(15 / 8) ≤ minEigenvalue (∑ p ∈ Finset.univ.filter fun p : Fin 5 × Fin 5 => p.1 < p.2,
      bond (x p.1) (x p.2) ((1 : ℝ) • 1)) := by
  set H := ∑ p ∈ Finset.univ.filter fun p : Fin 5 × Fin 5 => p.1 < p.2,
    bond (x p.1) (x p.2) ((1 : ℝ) • 1) with hH
  have hherm : H.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [hH, conjTranspose_sum]
    refine Finset.sum_congr rfl fun p hp => bond_isHermitian (fun h => ?_) _
    have h1 := (Finset.mem_filter.1 hp).2
    rw [hx h] at h1
    exact lt_irrefl _ h1
  have hsq : H + (15 / 8 : ℂ) • 1
      = ∑ μ, (1 / 2 : ℂ) • ((∑ i, spin (x i) μ)ᴴ * ∑ i, spin (x i) μ) := by
    have e1 : ∀ μ, (∑ i, spin (x i) μ)ᴴ = ∑ i, spin (x i) μ := fun μ => by
      rw [conjTranspose_sum]
      exact Finset.sum_congr rfl fun i _ => spin_isHermitian _ _
    have e3 : ∀ μ, (1 / 2 : ℂ) • ((∑ i, spin (x i) μ)ᴴ * ∑ i, spin (x i) μ)
        = ∑ p ∈ Finset.univ.filter (fun p : Fin 5 × Fin 5 => p.1 < p.2),
            spin (x p.1) μ * spin (x p.2) μ + (5 / 8 : ℂ) • 1 := fun μ => by
      rw [e1]
      exact half_square (fun i => spin (x i) μ) (fun i => spin_sq _ _)
        fun i j hij => spin_mul_comm (hx.ne hij) μ μ
    simp only [e3]
    rw [Finset.sum_add_distrib, Finset.sum_comm, hH]
    congr 1
    · exact Finset.sum_congr rfl fun p _ => bond_heisenberg _ _
    · rw [Fin.sum_univ_three, ← add_smul, ← add_smul]
      norm_num
  have hpos : (H + (15 / 8 : ℂ) • 1).PosSemidef := by
    rw [hsq]
    refine posSemidef_sum _ fun μ _ => ?_
    refine (posSemidef_conjTranspose_mul_self _).smul ?_
    rw [Complex.le_def]
    norm_num
  obtain ⟨φ, h1, h2⟩ := exists_ground_vector hherm
  have h3 := hpos.re_dotProduct_nonneg φ
  rw [add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul] at h3
  have h4 : star φ ⬝ᵥ φ = 1 := by
    have : star φ ⬝ᵥ φ = ((∑ a, ‖φ a‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [this, h1, Complex.ofReal_one]
  rw [h4] at h3
  simp only [smul_eq_mul, mul_one, map_add, RCLike.re_to_complex, h2] at h3
  norm_num at h3
  linarith

end Cluster

/-- The clusters of the example are the copies of the complete graph. -/
theorem pentads_cover (k : ℕ) : (pentads k).hamiltonian
    = ∑ a : Fin (k + 1), ∑ p ∈ Finset.univ.filter fun p : Fin 5 × Fin 5 => p.1 < p.2,
        bond (a, p.1) (a, p.2) ((1 : ℝ) • 1) := by
  have hz : zeeman (pentads k).B = 0 := by
    unfold zeeman
    simp [pentads]
  unfold SpinModel.hamiltonian
  rw [hz, add_zero, Finset.sum_sigma']
  symm
  refine Finset.sum_bij' (i := fun x _ => ((x.1, x.2.1), (x.1, x.2.2)))
    (j := fun e _ => ⟨e.1.1, (e.1.2, e.2.2)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a, p⟩ h
    simpa [pentads] using h
  · rintro ⟨⟨a, i⟩, ⟨b, j⟩⟩ h
    simp [pentads] at h ⊢
    exact h.2
  · rintro ⟨a, p⟩ _
    rfl
  · rintro ⟨⟨a, i⟩, ⟨b, j⟩⟩ h
    simp [pentads] at h
    simp [h.1]
  · rintro ⟨a, p⟩ _
    rfl

theorem pentads_bondSum (k : ℕ) : (pentads k).bondSum = 2 := by
  have h1 : ∀ e, sigmaMin ((pentads k).J e) = 1 := fun e => by
    change sigmaMin ((1 : ℝ) • 1) = 1
    rw [sigmaMin_smul_one, abs_one]
  have h2 : (pentads k).edges.card = (k + 1) * 10 := by
    have h3 : (pentads k).edges = (Finset.univ ×ˢ Finset.univ.filter fun p : Fin 5 × Fin 5 =>
        p.1 < p.2).map ⟨fun x : Fin (k + 1) × (Fin 5 × Fin 5) => ((x.1, x.2.1), (x.1, x.2.2)),
          fun x y h => by
            simp only [Prod.mk.injEq] at h
            exact Prod.ext h.1.1 (Prod.ext h.1.2 h.2.2)⟩ := by
      ext ⟨⟨a, i⟩, ⟨b, j⟩⟩
      simp only [pentads, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_product, Function.Embedding.coeFn_mk, Prod.exists, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, h5⟩
        exact ⟨a, i, j, h5, rfl⟩
      · rintro ⟨a', i', j', h5, h6⟩
        have h7 : ((a', i'), (a', j')) = ((a, i), (b, j)) := h6
        simp only [Prod.mk.injEq] at h7
        obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h7
        exact ⟨rfl, h5⟩
    rw [h3, Finset.card_map, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    congr 1
  unfold SpinModel.bondSum
  rw [Finset.sum_congr rfl fun e _ => h1 e, Finset.sum_const, h2]
  simp
  field_simp
  norm_num

/-- **The hypotheses of Theorem 2 hold together, with a positive floor.** For the sequence of
disjoint complete graphs on five sites, with the copies as clusters, `e = -3/8` and `s = 2`, so the
floor at temperature zero is `1/8`, and it survives at every `β > 8 ln 2`. -/
theorem theorem_2_example :
    ((1 / 8 : ℝ) : EReal)
      ≤ liminf (fun k => (optimalGroundCost (pentads k).hamiltonian : EReal)) atTop ∧
    ∀ β : ℝ, 8 * Real.log 2 < β →
      0 < liminf (fun k => (optimalCost β (pentads k).hamiltonian : EReal)) atTop := by
  obtain ⟨-, -, h1, h2⟩ := theorem_2_iii pentads (fun _ => Finset.univ)
    (fun k a => ∑ p ∈ Finset.univ.filter fun p : Fin 5 × Fin 5 => p.1 < p.2,
      bond (a, p.1) (a, p.2) ((1 : ℝ) • 1)) (-(3 / 8)) 2 (fun _ => 0) tendsto_const_nhds
    (fun k a _ => by
      unfold Matrix.IsHermitian
      rw [conjTranspose_sum]
      refine Finset.sum_congr rfl fun p hp => bond_isHermitian (fun h => ?_) _
      have h1 := (Finset.mem_filter.1 hp).2
      rw [(Prod.mk.inj h).2] at h1
      exact lt_irrefl _ h1)
    pentads_cover
    (fun k => by
      have h3 : ∀ a : Fin (k + 1), -(15 / 8) ≤ minEigenvalue
          (∑ p ∈ Finset.univ.filter fun p : Fin 5 × Fin 5 => p.1 < p.2,
            bond ((a, p.1) : Fin (k + 1) × Fin 5) (a, p.2) ((1 : ℝ) • 1)) := fun a =>
        complete_graph_bound (fun i => (a, i)) fun i j h => (Prod.mk.inj h).2
      have h4 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => h3 a
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
      rw [sub_zero, le_div_iff₀ (Nat.cast_pos.2 Fintype.card_pos)]
      refine le_trans (le_of_eq ?_) h4
      simp
      ring)
    (fun k => by rw [pentads_bondSum, sub_zero])
  have e1 : (-(3 / 8) + 1 / 4 * 2 : ℝ) = 1 / 8 := by norm_num
  rw [e1] at h1 h2
  refine ⟨h1, fun β hβ => (h2 β ?_).2 (by norm_num) ?_⟩
  · linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  · rw [div_lt_iff₀ (by norm_num)]
    linarith

end SignFloor
