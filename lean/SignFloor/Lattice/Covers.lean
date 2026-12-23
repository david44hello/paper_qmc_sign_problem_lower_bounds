/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SignFloor.Defs
public import SignFloor.Special

/-!
# The clusters of Table 1 cover their lattices, and least singular values of the couplings

The conditions on the integer data do not depend on the weights, so they are checked with all
weights equal to zero. For the weights it is enough to count how often each weight occurs at each
bond.
-/

@[expose] public section

open Matrix

namespace SignFloor

namespace Crystal

variable {d ns nb nc m ne : ℕ}

/-- All conditions of `IsCover` that do not contain the weights. -/
def IntegerConditions (K : Crystal d ns nb nc m ne) : Prop :=
  (∀ b i, |K.step b i| ≤ 1) ∧
  (∀ c p q i, |K.pos c p i - K.pos c q i| ≤ 2) ∧
  (∀ b b', K.src b = K.src b' → K.dst b = K.dst b' → K.step b = K.step b' → b = b') ∧
  (∀ b, K.src b = K.dst b → K.step b ≠ 0) ∧
  (∀ b b', K.src b = K.dst b' → K.dst b = K.src b' → K.step b + K.step b' ≠ 0) ∧
  (∀ c p q, K.sub c p = K.sub c q → K.pos c p = K.pos c q → p = q) ∧
  (∀ c e, K.sub c (K.tail c e) = K.src (K.kind c e)) ∧
  (∀ c e, K.sub c (K.head c e) = K.dst (K.kind c e)) ∧
  ∀ c e, K.pos c (K.head c e) = K.pos c (K.tail c e) + K.step (K.kind c e)

instance (K : Crystal d ns nb nc m ne) : Decidable K.IntegerConditions := by
  unfold IntegerConditions
  infer_instance

/-- The number of times that the weight `j` occurs at the bond `b`. -/
def weightCount (K : Crystal d ns nb nc m ne) {r : ℕ} (t : Fin nc → Fin ne → Fin r) (b : Fin nb)
    (j : Fin r) : ℕ :=
  ∑ c, ∑ e, if K.kind c e = b ∧ t c e = j then 1 else 0

theorem sum_weight_eq (K : Crystal d ns nb nc m ne) {r : ℕ} (t : Fin nc → Fin ne → Fin r)
    (v : Fin r → ℚ) (b : Fin nb) :
    ∑ c, ∑ e, (if K.kind c e = b then v (t c e) else 0) = ∑ j, (K.weightCount t b j : ℚ) * v j := by
  unfold weightCount
  simp only [Nat.cast_sum, Finset.sum_mul]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : K.kind c e = b <;> simp [h]

/-- A crystal whose weights are `v (t c e)` is covered if the integer conditions hold and the
weights at each bond, counted with their multiplicities, add up to one. -/
theorem isCover_of_count {K K₀ : Crystal d ns nb nc m ne} {r : ℕ} {t : Fin nc → Fin ne → Fin r}
    {v : Fin r → ℚ} {count : Fin nb → Fin r → ℕ} (h₀ : K₀.IntegerConditions)
    (hK : K = { K₀ with weight := fun c e => v (t c e) })
    (hcount : ∀ b j, K₀.weightCount t b j = count b j)
    (hv : ∀ b, ∑ j, (count b j : ℚ) * v j = 1) : K.IsCover := by
  subst hK
  refine ⟨h₀.1, h₀.2.1, h₀.2.2.1, h₀.2.2.2.1, h₀.2.2.2.2.1, h₀.2.2.2.2.2.1, h₀.2.2.2.2.2.2.1,
    h₀.2.2.2.2.2.2.2.1, h₀.2.2.2.2.2.2.2.2, fun b => ?_⟩
  refine (sum_weight_eq K₀ t v b).trans ?_
  simp only [hcount]
  exact hv b

end Crystal

section Covers

/-- The triangular lattice is covered by stars of seven sites. -/
theorem triangularStar_isCover {ws wr : ℚ} (h : 2 * ws + 2 * wr = 1) :
    (triangularStar ws wr).IsCover := by
  refine Crystal.isCover_of_count (K₀ := triangularStar 0 0) (v := ![ws, wr])
    (t := fun _ => ![0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1]) (count := fun _ => ![2, 2])
    (by decide +kernel) ?_ (by decide +kernel) fun b => ?_
  · unfold triangularStar
    congr 1
    funext c e
    fin_cases e <;> rfl
  · simpa [Fin.sum_univ_two] using h

/-- The square lattice is covered by blocks of `3 × 3` sites. -/
theorem squareBlock_isCover {w1c w1b w2c w2b : ℚ} (h₁ : 2 * w1c + 4 * w1b = 1)
    (h₂ : 2 * w2c + 2 * w2b = 1) : (squareBlock w1c w1b w2c w2b).IsCover := by
  refine Crystal.isCover_of_count (K₀ := squareBlock 0 0 0 0) (v := ![w1c, w1b, w2c, w2b])
    (t := fun _ => ![0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3])
    (count := ![![2, 4, 0, 0], ![2, 4, 0, 0], ![0, 0, 2, 2], ![0, 0, 2, 2]])
    (by decide +kernel) ?_ (by decide +kernel) fun b => ?_
  · unfold squareBlock
    congr 1
    funext c e
    fin_cases e <;> rfl
  · fin_cases b
    · simpa [Fin.sum_univ_four] using h₁
    · simpa [Fin.sum_univ_four] using h₁
    · simpa [Fin.sum_univ_four] using h₂
    · simpa [Fin.sum_univ_four] using h₂

/-- The kagome lattice is covered by Stars of David. -/
theorem kagomeStar_isCover {wi wo : ℚ} (h : wi + 2 * wo = 1) : (kagomeStar wi wo).IsCover := by
  refine Crystal.isCover_of_count (K₀ := kagomeStar 0 0) (v := ![wi, wo])
    (t := fun _ => ![0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1])
    (count := fun _ => ![1, 2]) (by decide +kernel) ?_ (by decide +kernel) fun b => ?_
  · unfold kagomeStar
    congr 1
    funext c e
    fin_cases e <;> rfl
  · simpa [Fin.sum_univ_two] using h

/-- The pyrochlore lattice is covered by pairs of tetrahedra. -/
theorem pyrochlorePair_isCover {ws wr : ℚ} (h : 2 * ws + 2 * wr = 1) :
    (pyrochlorePair ws wr).IsCover := by
  refine Crystal.isCover_of_count (K₀ := pyrochlorePair 0 0) (v := ![ws, wr])
    (t := ![![0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1], ![0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1],
      ![1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0], ![1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0]])
    (count := fun _ => ![2, 2]) (by decide +kernel) ?_ (by decide +kernel) fun b => ?_
  · unfold pyrochlorePair
    congr 1
    funext c e
    fin_cases c <;> fin_cases e <;> rfl
  · simpa [Fin.sum_univ_two] using h

end Covers

section Couplings

/-- The least singular value of `diag (x, y, z)`. -/
theorem sigmaMin_xyzCoupling (x y z : ℚ) :
    sigmaMin (xyzCoupling x y z) = min |(x : ℝ)| (min |(y : ℝ)| |(z : ℝ)|) := by
  unfold xyzCoupling
  rw [sigmaMin_diagonal, min_assoc]

/-- The least singular value of `diag (x, y, z)` with nonnegative entries. -/
theorem sigmaMin_xyzCoupling_of_nonneg {x y z : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    sigmaMin (xyzCoupling x y z) = ((min x (min y z) : ℚ) : ℝ) := by
  rw [sigmaMin_xyzCoupling, abs_of_nonneg (Rat.cast_nonneg.2 hx),
    abs_of_nonneg (Rat.cast_nonneg.2 hy), abs_of_nonneg (Rat.cast_nonneg.2 hz), Rat.cast_min,
    Rat.cast_min]

/-- The least singular value of `1 + [D]ₓ` is `1`. -/
theorem sigmaMin_dmCoupling (D : ℚ) : sigmaMin (dmCoupling D) = 1 := by
  have h : dmCoupling D = (1 : ℝ) • 1 + crossMatrix ![0, 0, (D : ℝ)] := by
    rw [dm_entries]
    simp [dmCoupling]
  rw [h, dm_min, abs_one]

end Couplings

end SignFloor
