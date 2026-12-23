/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SignFloor.Lattice.Model
public import SignFloor.Lattice.Covers

/-!
# Table 1: floors for periodic lattices from their clusters

Lower bounds for the least eigenvalues of the clusters give a floor for the least cost on every
periodic lattice, and in the thermodynamic limit.
-/

@[expose] public section

open Matrix Filter

namespace SignFloor

namespace Crystal

variable {d ns nb nc m ne : ℕ} {K : Crystal d ns nb nc m ne}

section Finite

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {ρ : (Fin d → ℤ) →+ G}

/-- The bounds for the clusters add up to a bound for each site of the periodic lattice. -/
theorem sum_cluster_ge (hK : K.IsCover) (hρ : IsLarge ρ)
    (J : Fin nb → Matrix (Fin 3) (Fin 3) ℝ) {e : Fin nc → ℝ}
    (he : ∀ c, e c ≤ minEigenvalue (K.clusterHamiltonian J c)) :
    (∑ c, e c) / ns ≤ (∑ y : G × Fin nc, minEigenvalue (K.translatedCluster ρ J y))
      / Fintype.card (G × Fin ns) := by
  have h1 : (∑ c, e c) / ns = (∑ y : G × Fin nc, e y.2) / Fintype.card (G × Fin ns) := by
    rw [sum_snd e, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    exact (mul_div_mul_left _ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)).symm
  rw [h1]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ => ?_) (Nat.cast_nonneg _)
  exact (he y.2).trans (minEigenvalue_cluster_le hK hρ J y)

/-- **Table 1, one periodic lattice** that does not identify cells at distance at most two
(`IsLarge`). If the least eigenvalue of each cluster `c` is at least `e c`, then the ground energy
per site is at least `(∑ c, e c) / ns`, the bond sum per site is the sum of the least singular
values of a cell divided by `ns`, and the least cost at temperature zero is at least the first
number plus a quarter of the second. -/
theorem crystal_floor (hK : K.IsCover) (hρ : IsLarge ρ)
    (J : Fin nb → Matrix (Fin 3) (Fin 3) ℝ) {e : Fin nc → ℝ}
    (he : ∀ c, e c ≤ minEigenvalue (K.clusterHamiltonian J c)) :
    (∑ c, e c) / ns
      ≤ minEigenvalue (K.model hK ρ hρ J).hamiltonian / Fintype.card (G × Fin ns) ∧
    (K.model hK ρ hρ J).bondSum = (∑ b, sigmaMin (J b)) / ns ∧
    (∑ c, e c) / ns + 1 / 4 * ((∑ b, sigmaMin (J b)) / ns)
      ≤ optimalGroundCost (K.model hK ρ hρ J).hamiltonian := by
  have h1 : (∑ c, e c) / ns
      ≤ minEigenvalue (K.model hK ρ hρ J).hamiltonian / Fintype.card (G × Fin ns) := by
    refine (sum_cluster_ge hK hρ J he).trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
    rw [model_cover]
    exact sum_minEigenvalue_le _ _ fun y _ => translatedCluster_isHermitian hK hρ J y
  have h2 := model_bondSum hK hρ J
  have h3 := (le_max_right _ _).trans (theorem_2_i_general (K.model hK ρ hρ J)).2
  rw [h2] at h3
  exact ⟨h1, h2, by linarith⟩

end Finite

section Limit

variable {G : ℕ → Type*} [∀ k, AddCommGroup (G k)] [∀ k, Fintype (G k)] [∀ k, DecidableEq (G k)]

/-- **Table 1, thermodynamic limit.** For every sequence of periodic lattices that do not identify
cells at distance at most two (`IsLarge`) the lower limit of the least cost at temperature zero is
at least `f = (∑ c, e c) / ns + (∑ b, σ_min (J b)) / (4 ns)`, and at inverse temperature `β` it is
at least `max (0, f - ln 2 / β)`. It is positive if `0 < f` and `ln 2 / f < β`. The limits are taken
in the extended real numbers. -/
theorem crystal_floor_limit (hns : 0 < ns) (hK : K.IsCover) (ρ : ∀ k, (Fin d → ℤ) →+ G k)
    (hρ : ∀ k, IsLarge (ρ k)) (J : Fin nb → Matrix (Fin 3) (Fin 3) ℝ) {e : Fin nc → ℝ}
    (he : ∀ c, e c ≤ minEigenvalue (K.clusterHamiltonian J c)) :
    let f : ℝ := (∑ c, e c) / ns + 1 / 4 * ((∑ b, sigmaMin (J b)) / ns)
    (f : EReal) ≤ liminf (fun k =>
      (optimalGroundCost (K.model hK (ρ k) (hρ k) J).hamiltonian : EReal)) atTop ∧
    ∀ β : ℝ, 0 < β →
      ((max 0 (f - Real.log 2 / β) : ℝ) : EReal) ≤ liminf (fun k =>
        (optimalCost β (K.model hK (ρ k) (hρ k) J).hamiltonian : EReal)) atTop ∧
      (0 < f → Real.log 2 / f < β → 0 < liminf (fun k =>
        (optimalCost β (K.model hK (ρ k) (hρ k) J).hamiltonian : EReal)) atTop) := by
  intro f
  have : Nonempty (Fin ns) := ⟨⟨0, hns⟩⟩
  have h := theorem_2_iii (fun k => K.model hK (ρ k) (hρ k) J) (fun _ => Finset.univ)
    (fun k => K.translatedCluster (ρ k) J) ((∑ c, e c) / ns) ((∑ b, sigmaMin (J b)) / ns)
    (fun _ => 0) tendsto_const_nhds
    (fun k y _ => translatedCluster_isHermitian hK (hρ k) J y)
    (fun k => model_cover hK (hρ k) J)
    (fun k => by
      rw [sub_zero]
      exact sum_cluster_ge hK (hρ k) J he)
    (fun k => by rw [sub_zero, model_bondSum])
  exact ⟨h.2.2.1, h.2.2.2⟩

end Limit

section Torus

/-- A torus is large if all its sides are at least three. -/
theorem torusHom_isLarge {L : Fin d → ℕ} (hL : ∀ i, 3 ≤ L i) : IsLarge (torusHom L) := by
  intro z hz hz2 h
  refine hz (funext fun i => ?_)
  have h1 : ((z i : ℤ) : ZMod (L i)) = 0 := congrFun h i
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
  refine Int.eq_zero_of_abs_lt_dvd h1 (lt_of_le_of_lt (hz2 i) ?_)
  have h2 := hL i
  omega

/-- The floor on a torus with all sides at least three. -/
theorem crystal_floor_torus (hK : K.IsCover) (L : Fin d → ℕ) [∀ i, NeZero (L i)]
    (hL : ∀ i, 3 ≤ L i) (J : Fin nb → Matrix (Fin 3) (Fin 3) ℝ) {e : Fin nc → ℝ}
    (he : ∀ c, e c ≤ minEigenvalue (K.clusterHamiltonian J c)) :
    (∑ c, e c) / ns ≤ minEigenvalue (K.model hK (torusHom L) (torusHom_isLarge hL) J).hamiltonian
      / Fintype.card (((i : Fin d) → ZMod (L i)) × Fin ns) ∧
    (K.model hK (torusHom L) (torusHom_isLarge hL) J).bondSum = (∑ b, sigmaMin (J b)) / ns ∧
    (∑ c, e c) / ns + 1 / 4 * ((∑ b, sigmaMin (J b)) / ns)
      ≤ optimalGroundCost (K.model hK (torusHom L) (torusHom_isLarge hL) J).hamiltonian :=
  crystal_floor hK (torusHom_isLarge hL) J he

/-- The floor in the limit of any sequence of tori with all sides at least three. -/
theorem crystal_floor_torus_limit (hns : 0 < ns) (hK : K.IsCover) (L : ℕ → Fin d → ℕ)
    [∀ k i, NeZero (L k i)] (hL : ∀ k i, 3 ≤ L k i) (J : Fin nb → Matrix (Fin 3) (Fin 3) ℝ)
    {e : Fin nc → ℝ} (he : ∀ c, e c ≤ minEigenvalue (K.clusterHamiltonian J c)) :
    let f : ℝ := (∑ c, e c) / ns + 1 / 4 * ((∑ b, sigmaMin (J b)) / ns)
    (f : EReal) ≤ liminf (fun k => (optimalGroundCost
      (K.model hK (torusHom (L k)) (torusHom_isLarge (hL k)) J).hamiltonian : EReal)) atTop ∧
    ∀ β : ℝ, 0 < β →
      ((max 0 (f - Real.log 2 / β) : ℝ) : EReal) ≤ liminf (fun k => (optimalCost β
        (K.model hK (torusHom (L k)) (torusHom_isLarge (hL k)) J).hamiltonian : EReal)) atTop ∧
      (0 < f → Real.log 2 / f < β → 0 < liminf (fun k => (optimalCost β
        (K.model hK (torusHom (L k)) (torusHom_isLarge (hL k)) J).hamiltonian : EReal)) atTop) :=
  crystal_floor_limit hns hK (fun k => torusHom (L k)) (fun k => torusHom_isLarge (hL k)) J he

end Torus

end Crystal

end SignFloor
