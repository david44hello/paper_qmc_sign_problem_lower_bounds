/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SignFloor.Certificate.Bound

/-!
# Certificates for clusters with a Dzyaloshinskii--Moriya coupling

The matrix elements are Gaussian integers after multiplication with `40000`. A Hermitian matrix
`X + i Y` is replaced by the real symmetric matrix with the blocks `X`, `-Y`, `Y`, `X`. The number
`x + c 2 ^ m` stands for the real part (`c = 0`) or the imaginary part (`c = 1`) of the component
`x` of a vector.
-/

@[expose] public section

open Matrix

namespace SignFloor.Certificate

variable {m : ℕ}

section Rows

/-- The entries of the edges in the row `i = x + c 2 ^ m`. -/
def dmEdgeRow (m i x c : ℕ) : List IntEdge → List (ℕ × ℕ × ℕ)
  | [] => []
  | e :: l => bif parallel e.t e.h x
      then (i, e.z, 0) :: dmEdgeRow m i x c l
      else (i, 0, e.z) :: ((x ^^^ (2 ^ e.t ^^^ 2 ^ e.h)) + c * 2 ^ m, e.b, 0) ::
        (bif Nat.beq (x / 2 ^ e.t % 2) c
          then ((x ^^^ (2 ^ e.t ^^^ 2 ^ e.h)) + (1 - c) * 2 ^ m, e.a, 0) :: dmEdgeRow m i x c l
          else ((x ^^^ (2 ^ e.t ^^^ 2 ^ e.h)) + (1 - c) * 2 ^ m, 0, e.a) :: dmEdgeRow m i x c l)

/-- The sparse row `i` of the real symmetric matrix that belongs to `40000 (H - E)` with
`e₀ = -40000 E`. In the edges, `a` is the imaginary amplitude for antiparallel spins. -/
def dmRow (m : ℕ) (E : List IntEdge) (e₀ i : ℕ) : List (ℕ × ℕ × ℕ) :=
  (i, e₀, 0) :: dmEdgeRow m i (i % 2 ^ m) (i / 2 ^ m) E

/-- The real part of an edge in the row `x` and the column `y`. -/
def dmRe (e : IntEdge) (x y : ℕ) : ℤ :=
  if y = x then (if parallel e.t e.h x then (e.z : ℤ) else -e.z)
    else if y = x ^^^ (2 ^ e.t ^^^ 2 ^ e.h) then (if parallel e.t e.h x then 0 else (e.b : ℤ))
      else 0

/-- The imaginary part of an edge in the row `x` and the column `y`. -/
def dmIm (e : IntEdge) (x y : ℕ) : ℤ :=
  if y = x ^^^ (2 ^ e.t ^^^ 2 ^ e.h) then
    (if parallel e.t e.h x then 0 else if x / 2 ^ e.t % 2 = 1 then (e.a : ℤ) else -e.a)
    else 0

theorem add_mul_inj {N u v c d : ℕ} (hu : u < N) (hv : v < N) :
    u + c * N = v + d * N ↔ v = u ∧ c = d := by
  constructor
  · intro h
    have hN : 0 < N := by omega
    have h1 := congrArg (· % N) h
    have h2 := congrArg (· / N) h
    simp only [Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ hN, Nat.mod_eq_of_lt hu,
      Nat.mod_eq_of_lt hv, Nat.div_eq_of_lt hu, Nat.div_eq_of_lt hv, zero_add] at h1 h2
    exact ⟨h1.symm, h2⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem valueAt_cons (y : ℕ × ℕ × ℕ) (l : List (ℕ × ℕ × ℕ)) (k : ℕ) :
    valueAt (y :: l) k = (if y.1 = k then (y.2.1 : ℤ) - y.2.2 else 0) + valueAt l k := rfl

/-- The value of the block matrix for the real part `u` and the imaginary part `v`. -/
def blockValue (c d : ℕ) (u v : ℤ) : ℤ := if c = d then u else if c = 1 then v else -v

theorem blockValue_add (c d : ℕ) (u v u' v' : ℤ) :
    blockValue c d (u + u') (v + v') = blockValue c d u v + blockValue c d u' v' := by
  unfold blockValue
  split_ifs <;> ring

theorem valueAt_dmEdgeRow (E : List IntEdge) (hlt : ∀ e ∈ E, e.t < m ∧ e.h < m)
    (hne : ∀ e ∈ E, e.t ≠ e.h) {x y c d : ℕ} (hx : x < 2 ^ m) (hy : y < 2 ^ m) (hc : c < 2)
    (hd : d < 2) : valueAt (dmEdgeRow m (x + c * 2 ^ m) x c E) (y + d * 2 ^ m)
      = blockValue c d (E.map fun e => dmRe e x y).sum (E.map fun e => dmIm e x y).sum := by
  induction E with
  | nil => simp [dmEdgeRow, valueAt, blockValue]
  | cons e l ih =>
    have h1 := ih (fun e he => hlt e (List.mem_cons_of_mem _ he))
      fun e he => hne e (List.mem_cons_of_mem _ he)
    have h2 := hlt e (by simp)
    have h3 := xor_mask_ne (hne e (by simp)) x
    have h4 : x ^^^ (2 ^ e.t ^^^ 2 ^ e.h) < 2 ^ m :=
      xor_lt (t := ⟨e.t, h2.1⟩) (h := ⟨e.h, h2.2⟩) hx
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, blockValue_add, ← h1,
      dmEdgeRow]
    generalize dmEdgeRow m (x + c * 2 ^ m) x c l = L
    unfold dmRe dmIm
    generalize x ^^^ (2 ^ e.t ^^^ 2 ^ e.h) = f at h3 h4 ⊢
    have h5 : 1 - c = d ↔ ¬c = d := by omega
    have h6 : ∀ b : ℕ, b % 2 = 1 ∨ b % 2 = 0 := fun b => by omega
    cases hp : parallel e.t e.h x
    · cases hb : Nat.beq (x / 2 ^ e.t % 2) c
      · have h7 : ¬x / 2 ^ e.t % 2 = c := fun h => by simp [h] at hb
        simp only [Bool.cond_false, valueAt_cons, add_mul_inj hx hy, add_mul_inj h4 hy, h5,
          Bool.false_eq_true, ite_false, ← add_assoc]
        congr 1
        unfold blockValue
        have h12 : c = 0 ∨ c = 1 := by omega
        rcases h6 (x / 2 ^ e.t) with h8 | h8 <;> rw [h8] at h7 ⊢ <;>
          by_cases h9 : c = d <;> by_cases h10 : y = x <;> by_cases h11 : y = f <;>
          rcases h12 with h12 | h12 <;>
          first
          | (exfalso; omega)
          | (simp [h9, h10, h11, h12, h3, h3.symm]; done)
          | (simp [h11, h12, h3]; omega)
      · have h7 : x / 2 ^ e.t % 2 = c := Nat.eq_of_beq_eq_true hb
        simp only [Bool.cond_false, Bool.cond_true, valueAt_cons, add_mul_inj hx hy,
          add_mul_inj h4 hy, h5, Bool.false_eq_true, ite_false, ← add_assoc]
        congr 1
        unfold blockValue
        rw [h7]
        by_cases h9 : c = d <;> by_cases h10 : y = x <;> by_cases h11 : y = f <;>
          by_cases h12 : c = 1 <;>
          first
          | (exfalso; omega)
          | (simp [h9, h10, h11, h12, h3, h3.symm]; done)
          | (simp [h11, h12, h3]; omega)
    · simp only [Bool.cond_true, valueAt_cons, add_mul_inj hx hy, ite_true]
      congr 1
      unfold blockValue
      by_cases h9 : c = d <;> by_cases h10 : y = x <;> simp [h9, h10]

theorem valueAt_dmRow (E : List IntEdge) (hlt : ∀ e ∈ E, e.t < m ∧ e.h < m)
    (hne : ∀ e ∈ E, e.t ≠ e.h) (e₀ : ℕ) {x y c d : ℕ} (hx : x < 2 ^ m) (hy : y < 2 ^ m)
    (hc : c < 2) (hd : d < 2) : valueAt (dmRow m E e₀ (x + c * 2 ^ m)) (y + d * 2 ^ m)
      = (if y = x ∧ c = d then (e₀ : ℤ) else 0)
        + blockValue c d (E.map fun e => dmRe e x y).sum (E.map fun e => dmIm e x y).sum := by
  have h1 : (x + c * 2 ^ m) % 2 ^ m = x := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
  have h2 : (x + c * 2 ^ m) / 2 ^ m = c := by
    rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hx, zero_add]
  rw [dmRow, h1, h2, valueAt_cons, valueAt_dmEdgeRow E hlt hne hx hy hc hd]
  simp only [add_mul_inj hx hy, Nat.cast_zero, sub_zero]

end Rows

section Form

/-- The matrix elements of a complex Hamiltonian, multiplied with `40000`, are the sums of the
Gaussian integers of its edges. -/
def RepresentsDm (E : List IntEdge) (H : Op (Fin m)) : Prop :=
  ∀ x < 2 ^ m, ∀ y < 2 ^ m, 40000 * H (state m x) (state m y)
    = (((E.map fun e => dmRe e x y).sum : ℤ) : ℂ)
      + (((E.map fun e => dmIm e x y).sum : ℤ) : ℂ) * Complex.I

theorem sum_two_mul {N : ℕ} (F : Fin (2 * N) → ℝ) :
    ∑ i, F i = ∑ x, F (finProdFinEquiv (0, x)) + ∑ x, F (finProdFinEquiv (1, x)) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- The certificate bounds the quadratic form of the complex matrix. -/
theorem dm_form_nonneg {E : List IntEdge} {H : Op (Fin m)} {P : Params} {cols : List ℕ} {e₀ : ℕ}
    (hH : H.IsHermitian) (hE : RepresentsDm E H) (hlt : ∀ e ∈ E, e.t < m ∧ e.h < m)
    (hne : ∀ e ∈ E, e.t ≠ e.h) (hS : 0 < P.S) (hn : 2 ^ (m + 1) ≤ 2 ^ P.d)
    (hP : sizeCheck P cols.length = true) (hc : colsCheck P cols = true)
    (h : ∀ i < 2 ^ (m + 1), rowCheck P cols (dmRow m E e₀ i) i = true)
    (ψ : Config (Fin m) → ℂ) :
    0 ≤ 40000 * (star ψ ⬝ᵥ H *ᵥ ψ).re + e₀ * ∑ s, ‖ψ s‖ ^ 2 := by
  have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, mul_comm]
  rw [hpow] at hn h
  let f : Fin (2 ^ m) → Config (Fin m) := fun x => state m x
  have hf : Function.Bijective f :=
    ⟨fun x y hxy => Fin.ext (state_injective x.2 y.2 hxy), fun s => by
      obtain ⟨x, hx, h1⟩ := state_surjective s
      exact ⟨⟨x, hx⟩, h1⟩⟩
  obtain ⟨U, hU⟩ : ∃ U : Fin (2 ^ m) → Fin (2 ^ m) → ℤ,
    ∀ x y, U x y = (E.map fun e => dmRe e x y).sum := ⟨_, fun _ _ => rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : Fin (2 ^ m) → Fin (2 ^ m) → ℤ,
    ∀ x y, W x y = (E.map fun e => dmIm e x y).sum := ⟨_, fun _ _ => rfl⟩
  have hV : ∀ x y, 40000 * H (f x) (f y) = (U x y : ℂ) + (W x y : ℂ) * Complex.I := fun x y => by
    rw [hU, hW]
    exact hE x x.2 y y.2
  have hre : ∀ x y, 40000 * (H (f x) (f y)).re = U x y := fun x y => by
    simpa using congrArg Complex.re (hV x y)
  have him : ∀ x y, 40000 * (H (f x) (f y)).im = W x y := fun x y => by
    simpa using congrArg Complex.im (hV x y)
  have hUs : ∀ x y, U x y = U y x := fun x y => by
    have h1 := congrArg Complex.re (hH.apply (f x) (f y))
    rw [Complex.star_def, Complex.conj_re] at h1
    have h2 : (U x y : ℝ) = U y x := by rw [← hre, ← hre, h1]
    exact_mod_cast h2
  have hWs : ∀ x y, W x y = -W y x := fun x y => by
    have h1 := congrArg Complex.im (hH.apply (f x) (f y))
    rw [Complex.star_def, Complex.conj_im] at h1
    have h2 : (W x y : ℝ) = -W y x := by rw [← him, ← him, ← h1]; ring
    exact_mod_cast h2
  let B : Fin (2 * 2 ^ m) → Fin (2 * 2 ^ m) → ℝ := fun i k => (valueAt (dmRow m E e₀ i) k : ℝ)
  have hB : ∀ (c d : Fin 2) (x y : Fin (2 ^ m)),
      B (finProdFinEquiv (c, x)) (finProdFinEquiv (d, y))
        = (if y = x ∧ c = d then (e₀ : ℝ) else 0) + (blockValue c d (U x y) (W x y) : ℤ) :=
    fun c d x y => by
      have h1 := valueAt_dmRow E hlt hne e₀ x.2 y.2 c.2 d.2
      simp only [B, finProdFinEquiv_apply_val, mul_comm (2 ^ m) _, h1, ← hU, ← hW, Fin.ext_iff]
      push_cast
      rfl
  have hBs : ∀ i k, B i k = B k i := fun i k => by
    obtain ⟨⟨c, x⟩, rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨⟨d, y⟩, rfl⟩ := finProdFinEquiv.surjective k
    rw [hB, hB]
    congr 1
    · exact if_congr ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩ rfl rfl
    · rw [hUs x y, hWs x y]
      fin_cases c <;> fin_cases d <;> simp [blockValue]
  have key := certificate_sound hS hn hP hc h (B := B) (fun _ _ => rfl) hBs fun i =>
    if (finProdFinEquiv.symm i).1 = 0 then (ψ (f (finProdFinEquiv.symm i).2)).re
      else (ψ (f (finProdFinEquiv.symm i).2)).im
  simp only [sum_two_mul, hB, Equiv.symm_apply_apply] at key
  have h1 : 40000 * (star ψ ⬝ᵥ H *ᵥ ψ).re = ∑ x, ∑ y,
      ((U x y : ℝ) * ((ψ (f x)).re * (ψ (f y)).re + (ψ (f x)).im * (ψ (f y)).im)
        - W x y * ((ψ (f x)).re * (ψ (f y)).im - (ψ (f x)).im * (ψ (f y)).re)) := by
    unfold dotProduct mulVec dotProduct
    rw [Complex.re_sum, Finset.mul_sum]
    symm
    refine Fintype.sum_bijective f hf _ _ fun x => ?_
    rw [Pi.star_apply, Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
    refine Fintype.sum_bijective f hf _ _ fun y => ?_
    rw [← hre, ← him]
    simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have h2 : ∑ s, ‖ψ s‖ ^ 2 = ∑ x, ((ψ (f x)).re ^ 2 + (ψ (f x)).im ^ 2) := by
    symm
    refine Fintype.sum_bijective f hf _ _ fun x => ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have h3 : ∀ x : Fin (2 ^ m), (e₀ : ℝ) * ((ψ (f x)).re ^ 2 + (ψ (f x)).im ^ 2)
      = ∑ y, if y = x then
        (e₀ : ℝ) * ((ψ (f x)).re * (ψ (f y)).re + (ψ (f x)).im * (ψ (f y)).im) else 0 :=
    fun x => by
      rw [Finset.sum_ite_eq' Finset.univ x, ite_eq_left (Finset.mem_univ x)]
      ring
  rw [h1, h2, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine key.trans_eq ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hxy : y = x <;> simp [hxy, blockValue] <;> ring

end Form

section Cluster

/-- The Hamiltonian of a cluster with Dzyaloshinskii--Moriya couplings is represented by its integer
edges. -/
theorem representsDm_dm {ne : ℕ} {t h : Fin ne → Fin m} (hth : ∀ e, t e ≠ h e)
    {w D : Fin ne → ℚ} {g b c : Fin ne → ℕ} (hg : ∀ e, (g e : ℚ) = 20000 * w e * D e)
    (hb : ∀ e, (b e : ℚ) = 20000 * w e) (hc : ∀ e, (c e : ℚ) = 10000 * w e) :
    RepresentsDm (List.ofFn fun e => IntEdge.mk (t e) (h e) (g e) (b e) (c e))
      (∑ e, ((w e : ℚ) : ℂ) • bond (t e) (h e) (dmCoupling (D e))) := by
  intro r hr s hs
  rw [Matrix.sum_apply, Finset.mul_sum, List.map_ofFn, List.sum_ofFn, List.map_ofFn,
    List.sum_ofFn, Int.cast_sum, Int.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  have h1 : state m s = state m r ↔ s = r := ⟨state_injective hs hr, fun h => by rw [h]⟩
  have h2 : state m s = flipTwo (t e) (h e) (state m r)
      ↔ s = r ^^^ (2 ^ (t e : ℕ) ^^^ 2 ^ (h e : ℕ)) := by
    rw [← state_xor (hth e)]
    exact ⟨state_injective hs (xor_lt hr), fun h => by rw [h]⟩
  have h3 : state m r (t e) = 0 ↔ ¬r / 2 ^ (t e : ℕ) % 2 = 1 := by
    unfold state
    rw [Nat.testBit_eq_decide_div_mod_eq]
    by_cases h4 : r / 2 ^ (t e : ℕ) % 2 = 1 <;> simp [h4]
  have h5 := xor_mask_ne (fun h6 => hth e (Fin.ext h6)) r
  have hg' : (g e : ℂ) = 20000 * w e * D e := by
    exact_mod_cast congrArg (Rat.cast : ℚ → ℂ) (hg e)
  have hb' : (b e : ℂ) = 20000 * w e := by exact_mod_cast congrArg (Rat.cast : ℚ → ℂ) (hb e)
  have hc' : (c e : ℂ) = 10000 * w e := by exact_mod_cast congrArg (Rat.cast : ℚ → ℂ) (hc e)
  rw [Matrix.smul_apply, bond_dm_apply (hth e), smul_eq_mul, Function.comp_apply,
    Function.comp_apply]
  unfold dmRe dmIm
  simp only [h1, h2, h3, parallel_iff]
  by_cases h7 : s = r
  · subst h7
    simp only [ite_true, ite_eq_right h5.symm]
    split_ifs <;> push_cast <;> simp only [hc'] <;> ring
  · simp only [ite_eq_right h7]
    split_ifs <;> push_cast <;> (try simp only [hg', hb']) <;> ring

/-- A certificate bounds the least eigenvalue of a cluster with Dzyaloshinskii--Moriya couplings. -/
theorem dm_cluster_bound {m ne : ℕ} {t h : Fin ne → Fin m} (hth : ∀ e, t e ≠ h e)
    {w D : Fin ne → ℚ} {g b c : Fin ne → ℕ} (hg : ∀ e, (g e : ℚ) = 20000 * w e * D e)
    (hb : ∀ e, (b e : ℚ) = 20000 * w e) (hc : ∀ e, (c e : ℚ) = 10000 * w e) {P : Params}
    {cols : List ℕ} {e₀ : ℕ} (hS : 0 < P.S) (hn : 2 ^ (m + 1) ≤ 2 ^ P.d)
    (hP : sizeCheck P cols.length = true) (hcols : colsCheck P cols = true)
    (hrow : ∀ i < 2 ^ (m + 1), rowCheck P cols
      (dmRow m (List.ofFn fun e => IntEdge.mk (t e) (h e) (g e) (b e) (c e)) e₀ i) i = true) :
    -(e₀ : ℝ) / 40000
      ≤ minEigenvalue (∑ e, ((w e : ℚ) : ℂ) • bond (t e) (h e) (dmCoupling (D e))) := by
  have hH : (∑ e, ((w e : ℚ) : ℂ) • bond (t e) (h e) (dmCoupling (D e))).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [conjTranspose_smul, (bond_isHermitian (hth e) _).eq]
    simp
  obtain ⟨φ, h1, h2⟩ := exists_ground_vector hH
  have h3 := dm_form_nonneg hH (representsDm_dm hth hg hb hc)
    (fun e he => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 he
      exact ⟨(t i).2, (h i).2⟩)
    (fun e he => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 he
      exact fun h4 => hth i (Fin.ext h4)) hS hn hP hcols hrow φ
  rw [h1, h2] at h3
  linarith

end Cluster

end SignFloor.Certificate
