/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SignFloor.Lattice.Embed
public import SignFloor.Defs

/-!
# The spin model of a crystal on a finite abelian group

For a homomorphism from `ℤᵈ` to a finite abelian group that does not identify near cells, the
periodic lattice is a finite simple graph. Its Hamiltonian is the sum of the translated clusters.
-/

@[expose] public section

open Matrix

namespace SignFloor

namespace Crystal

variable {d ns nb nc m ne : ℕ} {K : Crystal d ns nb nc m ne}

section Large

variable {G : Type*} [AddCommGroup G] {ρ : (Fin d → ℤ) →+ G}

/-- Near cells with the same image are equal. -/
theorem IsLarge.eq_of_map_eq (hρ : IsLarge ρ) {z w : Fin d → ℤ} (h : ρ z = ρ w)
    (hd : ∀ i, |z i - w i| ≤ 2) : z = w := by
  by_contra hne
  exact hρ (z - w) (sub_ne_zero.2 hne) hd (by rw [map_sub, h, sub_self])

theorem edge_injective (hK : K.IsCover) (hρ : IsLarge ρ) : Function.Injective (K.edge ρ) := by
  rintro ⟨x, b⟩ ⟨x', b'⟩ h
  simp only [edge, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, h1⟩, h2, h3⟩ := h
  have h4 : K.step b = K.step b' := hρ.eq_of_map_eq (add_left_cancel h2) fun i => by
    have h5 := abs_le.1 (hK.step_le b i)
    have h6 := abs_le.1 (hK.step_le b' i)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  rw [hK.bond_injective b b' h1 h3 h4]

/-- The site `p` of the translate by `y.1` of the cluster `y.2`. -/
def site (K : Crystal d ns nb nc m ne) (ρ : (Fin d → ℤ) →+ G) (y : G × Fin nc) (p : Fin m) :
    G × Fin ns :=
  (y.1 + ρ (K.pos y.2 p), K.sub y.2 p)

theorem site_injective (hK : K.IsCover) (hρ : IsLarge ρ) (y : G × Fin nc) :
    Function.Injective (K.site ρ y) := by
  intro p q h
  simp only [site, Prod.mk.injEq] at h
  exact hK.site_injective y.2 p q h.2
    (hρ.eq_of_map_eq (add_left_cancel h.1) fun i => hK.pos_le y.2 p q i)

theorem tail_ne_head (hK : K.IsCover) (c : Fin nc) (e : Fin ne) : K.tail c e ≠ K.head c e := by
  intro h
  refine hK.loopless (K.kind c e) ?_ ?_
  · rw [← hK.tail_sub, ← hK.head_sub, h]
  · have h1 := hK.head_pos c e
    rw [← h] at h1
    simpa using h1

/-- The bond `e` of a translated cluster is an edge of the periodic lattice. -/
theorem site_edge (hK : K.IsCover) (y : G × Fin nc) (e : Fin ne) :
    (K.site ρ y (K.tail y.2 e), K.site ρ y (K.head y.2 e))
      = K.edge ρ (y.1 + ρ (K.pos y.2 (K.tail y.2 e)), K.kind y.2 e) := by
  simp only [site, edge, hK.tail_sub, hK.head_sub, hK.head_pos, map_add, add_assoc]

end Large

noncomputable section

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {ρ : (Fin d → ℤ) →+ G}

omit [Fintype G] in
theorem pairCoupling_edge (hK : K.IsCover) (hρ : IsLarge ρ)
    (J : Fin nb → Matrix (Fin 3) (Fin 3) ℝ) (y : G × Fin nb) :
    K.pairCoupling ρ J (K.edge ρ y) = J y.2 := by
  unfold pairCoupling
  rw [Finset.sum_eq_single y.2]
  · exact ite_eq_left rfl
  · intro b _ hb
    refine ite_eq_right fun h => hb ?_
    exact congrArg Prod.snd (edge_injective hK hρ h)
  · simp

/-- The term of the bond `b` in the cell `x`. -/
def cellBond (K : Crystal d ns nb nc m ne) (ρ : (Fin d → ℤ) →+ G)
    (J : Fin nb → Matrix (Fin 3) (Fin 3) ℝ) (x : G) (b : Fin nb) : Op (G × Fin ns) :=
  bond (x, K.src b) (x + ρ (K.step b), K.dst b) (J b)

/-- The Hamiltonian is the sum over all cells and all bonds of a cell. -/
theorem model_hamiltonian (hK : K.IsCover) (hρ : IsLarge ρ)
    (J : Fin nb → Matrix (Fin 3) (Fin 3) ℝ) :
    (K.model hK ρ hρ J).hamiltonian
      = ∑ x : G, ∑ b, bond (x, K.src b) (x + ρ (K.step b), K.dst b) (J b) := by
  have hz : zeeman (K.model hK ρ hρ J).B = 0 := by
    simp [zeeman, model]
  unfold SpinModel.hamiltonian
  rw [hz, add_zero, ← Fintype.sum_prod_type']
  change ∑ e ∈ Finset.univ.image (K.edge ρ), bond e.1 e.2 (K.pairCoupling ρ J e) = _
  rw [Finset.sum_image fun y _ y' _ h => edge_injective hK hρ h]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [pairCoupling_edge hK hρ]
  rfl

omit [AddCommGroup G] [DecidableEq G] in
theorem sum_snd {k : ℕ} (f : Fin k → ℝ) :
    ∑ y : G × Fin k, f y.2 = Fintype.card G * ∑ c, f c := by
  rw [Fintype.sum_prod_type]
  simp

/-- The bond sum per site. -/
theorem model_bondSum (hK : K.IsCover) (hρ : IsLarge ρ)
    (J : Fin nb → Matrix (Fin 3) (Fin 3) ℝ) :
    (K.model hK ρ hρ J).bondSum = (∑ b, sigmaMin (J b)) / ns := by
  unfold SpinModel.bondSum
  change (∑ e ∈ Finset.univ.image (K.edge ρ), sigmaMin (K.pairCoupling ρ J e)) / _ = _
  rw [Finset.sum_image fun y _ y' _ h => edge_injective hK hρ h,
    Finset.sum_congr rfl fun y _ => by rw [pairCoupling_edge hK hρ],
    sum_snd fun b => sigmaMin (J b), Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  exact mul_div_mul_left _ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

/-- The translate by `y.1` of the cluster `y.2`, as an operator on the periodic lattice. -/
def translatedCluster (K : Crystal d ns nb nc m ne) (ρ : (Fin d → ℤ) →+ G)
    (J : Fin nb → Matrix (Fin 3) (Fin 3) ℝ) (y : G × Fin nc) : Op (G × Fin ns) :=
  ∑ e, ((K.weight y.2 e : ℚ) : ℂ) •
    bond (K.site ρ y (K.tail y.2 e)) (K.site ρ y (K.head y.2 e)) (J (K.kind y.2 e))

/-- The weights of the bonds of all clusters add up to one for each bond of the crystal. -/
theorem IsCover.sum_weight_smul (hK : K.IsCover) {M : Type*} [AddCommGroup M] [Module ℂ M]
    (S : Fin nb → M) :
    ∑ c, ∑ e, ((K.weight c e : ℚ) : ℂ) • S (K.kind c e) = ∑ b, S b := by
  have h1 : ∀ c e, ((K.weight c e : ℚ) : ℂ) • S (K.kind c e)
      = ∑ b, ((if K.kind c e = b then K.weight c e else 0 : ℚ) : ℂ) • S b := by
    intro c e
    rw [Finset.sum_eq_single (K.kind c e), ite_eq_left rfl]
    · intro b _ hb
      rw [ite_eq_right hb.symm, Rat.cast_zero, zero_smul]
    · simp
  have h2 : ∀ b, ∑ c, ∑ e, ((if K.kind c e = b then K.weight c e else 0 : ℚ) : ℂ) • S b = S b := by
    intro b
    have h3 := congrArg (fun q : ℚ => (q : ℂ)) (hK.cover b)
    simp only [Rat.cast_sum, Rat.cast_one] at h3
    simp only [← Finset.sum_smul]
    rw [h3, one_smul]
  simp only [h1]
  rw [Finset.sum_congr rfl fun c _ => Finset.sum_comm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => h2 b

/-- A bond of a translated cluster is a translated bond of the crystal. -/
theorem bond_site (hK : K.IsCover)
    (J : Fin nb → Matrix (Fin 3) (Fin 3) ℝ) (x : G) (c : Fin nc) (e : Fin ne) :
    bond (K.site ρ (x, c) (K.tail c e)) (K.site ρ (x, c) (K.head c e)) (J (K.kind c e))
      = K.cellBond ρ J (x + ρ (K.pos c (K.tail c e))) (K.kind c e) := by
  have h1 : K.site ρ (x, c) (K.tail c e)
      = (x + ρ (K.pos c (K.tail c e)), K.src (K.kind c e)) := by
    rw [← hK.tail_sub]
    rfl
  have h2 : K.site ρ (x, c) (K.head c e)
      = (x + ρ (K.pos c (K.tail c e)) + ρ (K.step (K.kind c e)), K.dst (K.kind c e)) := by
    rw [← hK.head_sub, add_assoc, ← map_add, ← hK.head_pos]
    rfl
  rw [h1, h2]
  rfl

/-- The Hamiltonian is the sum of all translated clusters. -/
theorem model_cover (hK : K.IsCover) (hρ : IsLarge ρ) (J : Fin nb → Matrix (Fin 3) (Fin 3) ℝ) :
    (K.model hK ρ hρ J).hamiltonian = ∑ y : G × Fin nc, K.translatedCluster ρ J y := by
  have h1 : ∀ (c : Fin nc) (e : Fin ne),
      ((K.weight c e : ℚ) : ℂ) • ∑ x : G, K.cellBond ρ J x (K.kind c e)
        = ∑ x : G, ((K.weight c e : ℚ) : ℂ) • bond (K.site ρ (x, c) (K.tail c e))
          (K.site ρ (x, c) (K.head c e)) (J (K.kind c e)) := by
    intro c e
    rw [← Finset.smul_sum, Finset.sum_congr rfl fun x _ => bond_site hK J x c e]
    exact congrArg _ (Equiv.sum_comp (Equiv.addRight (ρ (K.pos c (K.tail c e))))
      fun x => K.cellBond ρ J x (K.kind c e)).symm
  calc (K.model hK ρ hρ J).hamiltonian
      = ∑ b, ∑ x : G, K.cellBond ρ J x b := by
        rw [model_hamiltonian, Finset.sum_comm]
        rfl
    _ = ∑ c, ∑ e, ((K.weight c e : ℚ) : ℂ) • ∑ x : G, K.cellBond ρ J x (K.kind c e) :=
        (hK.sum_weight_smul fun b => ∑ x : G, K.cellBond ρ J x b).symm
    _ = ∑ c, ∑ x : G, K.translatedCluster ρ J (x, c) :=
        Finset.sum_congr rfl fun c _ =>
          (Finset.sum_congr rfl fun e _ => h1 c e).trans Finset.sum_comm
    _ = ∑ y : G × Fin nc, K.translatedCluster ρ J y :=
        (Fintype.sum_prod_type_right _).symm

theorem translatedCluster_isHermitian (hK : K.IsCover) (hρ : IsLarge ρ)
    (J : Fin nb → Matrix (Fin 3) (Fin 3) ℝ) (y : G × Fin nc) :
    (K.translatedCluster ρ J y).IsHermitian := by
  have h := sum_bond_isHermitian Finset.univ (fun e => K.site ρ y (K.tail y.2 e))
    (fun e => K.site ρ y (K.head y.2 e))
    (fun e => (site_injective hK hρ y).ne (tail_ne_head hK y.2 e))
    (fun e => (K.weight y.2 e : ℝ)) fun e => J (K.kind y.2 e)
  simp only [Complex.ofReal_ratCast] at h
  exact h

/-- The least eigenvalue of a cluster on its own sites is a lower bound for each translate. -/
theorem minEigenvalue_cluster_le (hK : K.IsCover) (hρ : IsLarge ρ)
    (J : Fin nb → Matrix (Fin 3) (Fin 3) ℝ) (y : G × Fin nc) :
    minEigenvalue (K.clusterHamiltonian J y.2) ≤ minEigenvalue (K.translatedCluster ρ J y) := by
  have h := minEigenvalue_sum_bond_le (site_injective hK hρ y) Finset.univ (K.tail y.2) (K.head y.2)
    (tail_ne_head hK y.2) (fun e => (K.weight y.2 e : ℝ)) fun e => J (K.kind y.2 e)
  simp only [Complex.ofReal_ratCast] at h
  exact h

end

end Crystal

end SignFloor
