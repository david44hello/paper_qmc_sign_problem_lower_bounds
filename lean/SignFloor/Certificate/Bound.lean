/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SignFloor.Certificate.Fast
public import SignFloor.Certificate.Spin
public import SignFloor.Paper.Lemma1

/-!
# Lower bounds for the least eigenvalue from certificates
-/

@[expose] public section

open Matrix

namespace SignFloor.Certificate

variable {m : ℕ}

/-- The matrix elements of a real Hamiltonian, multiplied with `40000`, are the sums of the integer
values of its edges. -/
def Represents (E : List IntEdge) (H : Op (Fin m)) : Prop :=
  ∀ x < 2 ^ m, ∀ y < 2 ^ m,
    40000 * H (state m x) (state m y) = (((E.map fun e => edgeValue e x y).sum : ℤ) : ℂ)

/-- A numbering of basis states that is closed under the amplitudes of the edges. -/
structure Numbering (m n : ℕ) (E : List IntEdge) (st rk : ℕ → ℕ) : Prop where
  lt : ∀ i < n, st i < 2 ^ m
  rk_st : ∀ i < n, rk (st i) = i
  closed : ∀ i < n, ∀ e ∈ E, (if parallel e.t e.h (st i) then e.a else e.b) ≠ 0 →
    ∃ j < n, st j = st i ^^^ (2 ^ e.t ^^^ 2 ^ e.h)

theorem valueAt_spinRow {n : ℕ} {E : List IntEdge} {st rk : ℕ → ℕ} (hN : Numbering m n E st rk)
    (hne : ∀ e ∈ E, e.t ≠ e.h) (e₀ : ℕ) {i k : ℕ} (hi : i < n) (hk : k < n) :
    valueAt (spinRow st rk E e₀ i) k
      = (if i = k then (e₀ : ℤ) else 0) + (E.map fun e => edgeValue e (st i) (st k)).sum := by
  have h1 : st k = st i ↔ k = i :=
    ⟨fun h => by rw [← hN.rk_st k hk, h, hN.rk_st i hi], fun h => by rw [h]⟩
  rw [← valueAt_edgeRow (rk := rk) E hne h1 fun e he h2 => ?_]
  · simp [spinRow, valueAt]
  · obtain ⟨j, hj, h3⟩ := hN.closed i hi e he h2
    rw [← h3, hN.rk_st j hj]
    exact ⟨fun h => by rw [h], fun h => by rw [← hN.rk_st k hk, h, hN.rk_st j hj]⟩

/-- The certificate bounds the quadratic form on all vectors that live on the numbered states. -/
theorem form_nonneg {n : ℕ} {E : List IntEdge} {st rk : ℕ → ℕ} {H : Op (Fin m)} {P : Params}
    {cols : List ℕ} {e₀ : ℕ} (hH : H.IsHermitian) (hE : Represents E H)
    (hN : Numbering m n E st rk) (hne : ∀ e ∈ E, e.t ≠ e.h) (hS : 0 < P.S) (hn : n ≤ 2 ^ P.d)
    (hP : sizeCheck P cols.length = true) (hc : colsCheck P cols = true)
    (h : ∀ i < n, rowCheck P cols (spinRow st rk E e₀ i) i = true) (ψ : Config (Fin m) → ℂ)
    (hψ : ∀ s, ψ s ≠ 0 → ∃ i < n, state m (st i) = s) :
    0 ≤ 40000 * (star ψ ⬝ᵥ H *ᵥ ψ).re + e₀ * ∑ s, ‖ψ s‖ ^ 2 := by
  let f : Fin n → Config (Fin m) := fun i => state m (st i)
  have hf : Function.Injective f := fun i j hij => by
    have h1 := state_injective (hN.lt i i.2) (hN.lt j j.2) hij
    exact Fin.ext (by rw [← hN.rk_st i i.2, h1, hN.rk_st j j.2])
  have hzero : ∀ s ∉ Set.range f, ψ s = 0 := fun s hs => by
    by_contra h1
    obtain ⟨i, hi, h2⟩ := hψ s h1
    exact hs ⟨⟨i, hi⟩, h2⟩
  let V : Fin n → Fin n → ℤ := fun i k => (E.map fun e => edgeValue e (st i) (st k)).sum
  have hV : ∀ i k, 40000 * H (f i) (f k) = (V i k : ℂ) := fun i k =>
    hE _ (hN.lt i i.2) _ (hN.lt k k.2)
  have hVs : ∀ i k, V i k = V k i := fun i k => by
    have h1 := congrArg star (hV i k)
    rw [star_mul', hH.apply, Complex.star_def, map_intCast] at h1
    have h2 : (starRingEnd ℂ) 40000 = 40000 := Complex.conj_ofNat 40000
    rw [h2, hV] at h1
    exact_mod_cast h1.symm
  let B : Fin n → Fin n → ℝ := fun i k => (if i = k then (e₀ : ℝ) else 0) + V i k
  have hB : ∀ i k, B i k = (valueAt (spinRow st rk E e₀ i) k : ℝ) := fun i k => by
    rw [valueAt_spinRow hN hne e₀ i.2 k.2]
    simp only [B, V, Fin.ext_iff]
    push_cast
    rfl
  have key := certificate_sound hS hn hP hc h hB fun i k => by
    simp only [B, hVs i k, eq_comm]
  have h1 : (star ψ ⬝ᵥ H *ᵥ ψ) = ∑ i, ∑ k, star (ψ (f i)) * H (f i) (f k) * ψ (f k) := by
    unfold dotProduct mulVec dotProduct
    symm
    refine Fintype.sum_of_injective f hf _ _ (fun s hs => by simp [hzero s hs]) fun i => ?_
    rw [Pi.star_apply, Finset.mul_sum]
    refine Fintype.sum_of_injective f hf _ _ (fun s hs => by simp [hzero s hs]) fun k => ?_
    ring
  have h2 : ∑ s, ‖ψ s‖ ^ 2 = ∑ i, ‖ψ (f i)‖ ^ 2 := by
    symm
    exact Fintype.sum_of_injective f hf _ _ (fun s hs => by simp [hzero s hs]) fun i => rfl
  have h3 : ∀ i k, 40000 * (star (ψ (f i)) * H (f i) (f k) * ψ (f k)).re
      = V i k * ((ψ (f i)).re * (ψ (f k)).re + (ψ (f i)).im * (ψ (f k)).im) := fun i k => by
    have h4 : 40000 * (star (ψ (f i)) * H (f i) (f k) * ψ (f k))
        = ((V i k : ℝ) : ℂ) * (star (ψ (f i)) * ψ (f k)) := by
      rw [Complex.ofReal_intCast, ← hV]
      ring
    have h5 := congrArg Complex.re h4
    rw [Complex.re_ofReal_mul] at h5
    have h6 : (40000 * (star (ψ (f i)) * H (f i) (f k) * ψ (f k))).re
        = 40000 * (star (ψ (f i)) * H (f i) (f k) * ψ (f k)).re := by
      have h7 : (40000 : ℂ) = ((40000 : ℝ) : ℂ) := by norm_num
      rw [h7, Complex.re_ofReal_mul]
    rw [← h6, h5]
    simp [Complex.mul_re]
  have h4 : ∀ x : Fin n → ℝ, ∑ i, ∑ k, B i k * x i * x k
      = e₀ * ∑ i, x i ^ 2 + ∑ i, ∑ k, (V i k : ℝ) * (x i * x k) := fun x => by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [B, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun k _ => by ring
  have h5 := key fun i => (ψ (f i)).re
  have h6 := key fun i => (ψ (f i)).im
  rw [h4] at h5 h6
  have h7 : 40000 * (star ψ ⬝ᵥ H *ᵥ ψ).re
      = ∑ i, ∑ k, (V i k : ℝ) * ((ψ (f i)).re * (ψ (f k)).re)
        + ∑ i, ∑ k, (V i k : ℝ) * ((ψ (f i)).im * (ψ (f k)).im) := by
    rw [h1, Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [h3]; ring
  have h8 : ∑ s, ‖ψ s‖ ^ 2 = ∑ i, (ψ (f i)).re ^ 2 + ∑ i, (ψ (f i)).im ^ 2 := by
    rw [h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [h7, h8]
  linarith

/-- All basis states, in their natural order. -/
theorem numbering_id {E : List IntEdge} (hlt : ∀ e ∈ E, e.t < m ∧ e.h < m) :
    Numbering m (2 ^ m) E id id :=
  ⟨fun _ hi => hi, fun _ _ => rfl, fun i hi e he _ =>
    ⟨_, xor_lt (t := ⟨e.t, (hlt e he).1⟩) (h := ⟨e.h, (hlt e he).2⟩) hi, rfl⟩⟩

/-- A certificate for all basis states bounds the least eigenvalue. -/
theorem le_minEigenvalue {E : List IntEdge} {H : Op (Fin m)} {P : Params} {cols : List ℕ} {e₀ : ℕ}
    (hH : H.IsHermitian) (hE : Represents E H) (hlt : ∀ e ∈ E, e.t < m ∧ e.h < m)
    (hne : ∀ e ∈ E, e.t ≠ e.h) (hS : 0 < P.S) (hn : 2 ^ m ≤ 2 ^ P.d)
    (hP : sizeCheck P cols.length = true) (hc : colsCheck P cols = true)
    (h : ∀ i < 2 ^ m, rowCheck P cols (spinRow id id E e₀ i) i = true) :
    -(e₀ : ℝ) / 40000 ≤ minEigenvalue H := by
  obtain ⟨φ, h1, h2⟩ := exists_ground_vector hH
  have h3 := form_nonneg hH hE (numbering_id hlt) hne hS hn hP hc h φ fun s _ => state_surjective s
  rw [h1, h2] at h3
  linarith

/-- The Hamiltonian of a cluster with diagonal couplings is represented by its integer edges. -/
theorem represents_xyz {ne : ℕ} {t h : Fin ne → Fin m} (hth : ∀ e, t e ≠ h e)
    {w x y z : Fin ne → ℚ} {a b c : Fin ne → ℕ} (ha : ∀ e, (a e : ℚ) = 10000 * w e * (x e - y e))
    (hb : ∀ e, (b e : ℚ) = 10000 * w e * (x e + y e)) (hc : ∀ e, (c e : ℚ) = 10000 * w e * z e) :
    Represents (List.ofFn fun e => IntEdge.mk (t e) (h e) (a e) (b e) (c e))
      (∑ e, ((w e : ℚ) : ℂ) • bond (t e) (h e) (xyzCoupling (x e) (y e) (z e))) := by
  intro r hr s hs
  rw [Matrix.sum_apply, Finset.mul_sum, List.map_ofFn, List.sum_ofFn, Int.cast_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  have h1 : state m s = state m r ↔ s = r := ⟨state_injective hs hr, fun h => by rw [h]⟩
  have h2 : state m s = flipTwo (t e) (h e) (state m r)
      ↔ s = r ^^^ (2 ^ (t e : ℕ) ^^^ 2 ^ (h e : ℕ)) := by
    rw [← state_xor (hth e)]
    exact ⟨state_injective hs (xor_lt hr), fun h => by rw [h]⟩
  have ha' : (a e : ℂ) = 10000 * w e * (x e - y e) := by
    exact_mod_cast congrArg (Rat.cast : ℚ → ℂ) (ha e)
  have hb' : (b e : ℂ) = 10000 * w e * (x e + y e) := by
    exact_mod_cast congrArg (Rat.cast : ℚ → ℂ) (hb e)
  have hc' : (c e : ℂ) = 10000 * w e * z e := by exact_mod_cast congrArg (Rat.cast : ℚ → ℂ) (hc e)
  rw [Matrix.smul_apply, bond_xyz_apply (hth e), smul_eq_mul, Function.comp_apply]
  unfold edgeValue
  simp only [h1, h2, parallel_iff]
  split_ifs <;> push_cast <;> (try simp only [ha', hb', hc']) <;> ring

end SignFloor.Certificate
