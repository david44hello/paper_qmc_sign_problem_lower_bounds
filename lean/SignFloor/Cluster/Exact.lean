/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SignFloor.Cluster.Schatten
public import SignFloor.Paper.Theorem1

/-!
# Exact trace norms for controlled bases and for vanishing Gram blocks
-/

@[expose] public section

open Matrix
open scoped Kronecker ComplexOrder

namespace SignFloor

section Monomial

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The phase of a complex number, with value `1` at `0`. -/
noncomputable def phase (z : ℂ) : ℂ := if z = 0 then 1 else z / ‖z‖

theorem norm_phase (z : ℂ) : ‖phase z‖ = 1 := by
  unfold phase
  split_ifs with h
  · simp
  · rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h)]

theorem conj_phase_mul (z : ℂ) : (starRingEnd ℂ) (phase z) * z = (‖z‖ : ℂ) := by
  unfold phase
  split_ifs with h
  · simp [h]
  · have h1 : ((‖z‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h)
    rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq, div_eq_iff h1]
    push_cast
    ring

/-- If the nonzero entries of `X` lie on the graph of a permutation, the trace norm is the sum of
the moduli of the entries. -/
theorem traceNorm_monomial (X : Matrix m m ℂ) (π : Equiv.Perm m)
    (h : ∀ p q, q ≠ π p → X p q = 0) : traceNorm X = entryNorm X := by
  apply le_antisymm (traceNorm_le_entryNorm X)
  let W : Matrix m m ℂ := fun p q => if q = π p then phase (X p q) else 0
  have hW : W ∈ unitaryGroup m ℂ := by
    rw [mem_unitaryGroup_iff]
    ext p q
    rw [Matrix.mul_apply, Finset.sum_eq_single (π p) (fun r _ hr => by simp [W, hr]) (by simp),
      star_apply]
    by_cases hpq : p = q
    · subst hpq
      simp only [W, ite_true, Matrix.one_apply_eq, RCLike.star_def]
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_phase]
      simp
    · have h1 : π p ≠ π q := fun hc => hpq (π.injective hc)
      simp [W, h1, Matrix.one_apply_ne hpq]
  have h1 : hs W X = (entryNorm X : ℂ) := by
    unfold hs entryNorm
    push_cast
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : q = π p
    · simp only [W, hq, ite_true]
      exact conj_phase_mul _
    · simp [W, hq, h p q hq]
  have h2 := hs_le_traceNorm (unitary_contraction hW) X
  rw [h1, Complex.norm_real] at h2
  exact (le_abs_self _).trans h2

end Monomial

section Controlled

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- The controlled rotation `∑_k u_k ⊗ |k⟩⟨k|`: the site `a` is rotated by an element of `SU(2)`
that depends on the state `k` of the other sites. -/
noncomputable def controlled (a : A) (u : Config A → specialUnitaryGroup (Fin 2) ℂ) : Op A :=
  fun s t => if ∀ k, k ≠ a → s k = t k then (u t).1 (s a) (t a) else 0

/-- The rotation `u` depends only on the sites other than `a`. -/
def IsControl (a : A) (u : Config A → specialUnitaryGroup (Fin 2) ℂ) : Prop :=
  ∀ s t : Config A, (∀ k, k ≠ a → s k = t k) → u s = u t

theorem sum_fiber (a : A) (s : Config A) (f : Config A → ℂ) :
    ∑ x : Config A, (if ∀ k, k ≠ a → x k = s k then f x else 0)
      = ∑ c : Fin 2, f (Function.update s a c) := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun c _ => Function.update s a c) ?_ ?_ ?_ ?_
  · intro c _
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, fun k hk => Function.update_of_ne hk _ _⟩
  · intro c _ c' _ h
    have := congrFun h a
    simpa using this
  · intro x hx
    refine ⟨x a, Finset.mem_univ _, ?_⟩
    funext k
    by_cases hk : k = a
    · subst hk
      simp
    · rw [Function.update_of_ne hk]
      exact ((Finset.mem_filter.1 hx).2 k hk).symm
  · intro c _
    rfl

/-- A controlled rotation acts on the Pauli matrices of its site block by block. -/
theorem rotated_controlled {a : A} {u : Config A → specialUnitaryGroup (Fin 2) ℂ}
    (hu : IsControl a u) (x : Matrix (Fin 2) (Fin 2) ℂ) (s t : Config A) :
    rotated (controlled a u) (onSite a x) s t
      = if ∀ k, k ≠ a → s k = t k then ((u t).1ᴴ * x * (u t).1) (s a) (t a) else 0 := by
  have h1 : ∀ y, ((controlled a u)ᴴ * onSite a x) s y
      = if ∀ k, k ≠ a → s k = y k then ((u s).1ᴴ * x) (s a) (y a) else 0 := by
    intro y
    rw [Matrix.mul_apply]
    have h2 : ∀ z, (controlled a u)ᴴ s z * onSite a x z y
        = if ∀ k, k ≠ a → z k = s k then
          (if ∀ k, k ≠ a → s k = y k then star ((u s).1 (z a) (s a)) * x (z a) (y a) else 0)
          else 0 := by
      intro z
      rw [conjTranspose_apply, onSite_apply]
      unfold controlled
      by_cases hz : ∀ k, k ≠ a → z k = s k
      · rw [ite_eq_left hz, ite_eq_left hz]
        by_cases hy : ∀ k, k ≠ a → s k = y k
        · rw [ite_eq_left hy, ite_eq_left fun k hk => (hz k hk).trans (hy k hk)]
        · rw [ite_eq_right hy, ite_eq_right fun h => hy fun k hk => (hz k hk).symm.trans (h k hk),
            mul_zero]
      · rw [ite_eq_right hz, ite_eq_right hz, star_zero, zero_mul]
    rw [Finset.sum_congr rfl fun z _ => h2 z, sum_fiber]
    split_ifs with hy
    · rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun c _ => by simp [conjTranspose_apply]
    · simp
  unfold rotated
  rw [Matrix.mul_apply]
  have h3 : ∀ y, ((controlled a u)ᴴ * onSite a x) s y * controlled a u y t
      = if ∀ k, k ≠ a → y k = t k then
        (if ∀ k, k ≠ a → s k = t k then ((u t).1ᴴ * x) (s a) (y a) * (u t).1 (y a) (t a) else 0)
        else 0 := by
    intro y
    rw [h1]
    unfold controlled
    by_cases hy : ∀ k, k ≠ a → y k = t k
    · rw [ite_eq_left hy, ite_eq_left hy]
      by_cases hs : ∀ k, k ≠ a → s k = t k
      · rw [ite_eq_left hs, ite_eq_left fun k hk => (hs k hk).trans (hy k hk).symm, hu s t hs]
      · rw [ite_eq_right hs, ite_eq_right fun h => hs fun k hk => (h k hk).trans (hy k hk),
          zero_mul]
    · rw [ite_eq_right hy, ite_eq_right hy, mul_zero]
  rw [Finset.sum_congr rfl fun y _ => h3 y, sum_fiber]
  split_ifs with hs
  · rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun c _ => by simp
  · simp

theorem controlled_unitary {a : A} {u : Config A → specialUnitaryGroup (Fin 2) ℂ}
    (hu : IsControl a u) : controlled a u ∈ unitaryGroup (Config A) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  have h := fun s t => rotated_controlled hu 1 s t
  have h1 : (controlled a u)ᴴ * controlled a u = rotated (controlled a u) (onSite a 1) := by
    rw [onSite_one]
    unfold rotated
    rw [mul_one]
  rw [h1]
  ext s t
  rw [h, mul_one, show (u t).1ᴴ * (u t).1 = 1 from mem_unitaryGroup_iff'.1 (u t).2.1,
    Matrix.one_apply, Matrix.one_apply]
  by_cases hst : s = t
  · subst hst
    simp
  · rw [ite_eq_right hst]
    split_ifs with h2 h3
    · exact absurd (funext fun k => by
        by_cases hk : k = a
        · rw [hk, h3]
        · exact h2 k hk) hst
    · rfl
    · rfl

theorem twoSpin_flip_norm (M : Matrix (Fin 3) (Fin 3) ℝ) (x y : Fin 2) :
    ‖twoSpin M (x, y) (x + 1, y + 1)‖ = if x = y then ‖flipEqual M‖ else ‖flipOpposite M‖ := by
  have h := bond_flipPair (V := Fin 2) (i := 0) (j := 1) (by decide) M ![x, y]
  rw [bond_apply (by decide), ite_eq_left (fun k h1 h2 => by fin_cases k <;> simp at h1 h2)] at h
  rw [twoSpin_apply]
  simpa [flipPair] using h

end Controlled

end SignFloor
