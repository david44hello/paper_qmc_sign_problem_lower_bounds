/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib

/-!
# Exact certificates for positive semidefinite integer matrices

A certificate for an integer matrix `B` is an integer matrix `L` such that `S B - L Lᵀ` is
diagonally dominant. The columns of `L` are packed into large natural numbers, so that one row of
`L Lᵀ` costs one multiplication for each column.
-/

@[expose] public section

namespace SignFloor.Certificate

/-- The sizes in a certificate: the entries of `L`, shifted by `c`, have `h` bits, a packed row has
`2 ^ d` digits of `w` bits, and `S` is the scale of the matrix. The entries of the remainder
`S B - L Lᵀ - G` have modulus at most `2 ^ t`. -/
structure Params where
  /-- The number of bits of an entry of the shifted factor. -/
  h : ℕ
  /-- The number of bits of a digit of a packed row. -/
  w : ℕ
  /-- The logarithm of the number of digits. -/
  d : ℕ
  /-- The shift of the entries of the factor. -/
  c : ℕ
  /-- The logarithm of the bound for the entries of the remainder. -/
  t : ℕ
  /-- The multiple of the identity in the remainder. -/
  G : ℕ
  /-- The scale of the matrix. -/
  S : ℕ
  /-- A bound for the scaled entries of the matrix. -/
  vmax : ℕ

/-- The packed sum `∑ l_{ij} l_{kj}` of a row. -/
def rowMul (P : Params) (i : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => x / 2 ^ (P.w * i) % 2 ^ P.w * x + rowMul P i xs

/-- The sum of the shifted entries of a row of the factor. -/
def rowSum (P : Params) (i : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => x / 2 ^ (P.w * i) % 2 ^ P.w + rowSum P i xs

/-- The packed sum of all columns. -/
def colSum : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + colSum xs

/-- The packed positive parts of a sparse row. An entry `(k, p, q)` stands for the value `p - q` in
column `k`. The large factor of a product comes first, because some kernels multiply much faster in
this order. -/
def packPos (P : Params) : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | y :: l => 2 ^ (P.w * y.1) * (P.S * y.2.1) + packPos P l

/-- The packed negative parts of a sparse row. -/
def packNeg (P : Params) : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | y :: l => 2 ^ (P.w * y.1) * (P.S * y.2.2) + packNeg P l

/-- The sum of the moduli in a sparse row. -/
def rowBound : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | y :: l => y.2.1 + y.2.2 + rowBound l

/-- All columns in a sparse row are less than `D`. -/
def rowRange (D : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | y :: l => Nat.blt y.1 D && rowRange D l

/-- The number with all digits equal to one. -/
def ones (P : Params) : ℕ := (2 ^ (P.w * 2 ^ P.d) - 1) / (2 ^ P.w - 1)

/-- The larger side of the packed identity for row `i`. -/
def lhs (P : Params) (cols : List ℕ) (r : List (ℕ × ℕ × ℕ)) (i : ℕ) : ℕ :=
  rowMul P i cols + (cols.length * P.c * P.c + 2 ^ P.t) * ones P + packNeg P r
    + P.G * 2 ^ (P.w * i)

/-- The smaller side of the packed identity for row `i`. -/
def rhs (P : Params) (cols : List ℕ) (r : List (ℕ × ℕ × ℕ)) (i : ℕ) : ℕ :=
  P.c * colSum cols + P.c * rowSum P i cols * ones P + packPos P r

/-- The test for row `i`. All digits of the difference have at most `t + 1` bits. -/
def rowCheck (P : Params) (cols : List ℕ) (r : List (ℕ × ℕ × ℕ)) (i : ℕ) : Bool :=
  Nat.ble (rhs P cols r i) (lhs P cols r i) &&
  (Nat.beq (Nat.land (lhs P cols r i - rhs P cols r i) (ones P * (2 ^ P.w - 2 ^ (P.t + 1)))) 0 &&
  (Nat.ble (P.S * rowBound r) P.vmax && rowRange (2 ^ P.d) r))

/-- The tests for the rows `lo, …, lo + len - 1` of a sparse matrix. -/
def blockCheck (P : Params) (cols : List ℕ) (ent : ℕ → List (ℕ × ℕ × ℕ)) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => rowCheck P cols (ent (lo + len)) (lo + len) && blockCheck P cols ent lo len

/-- The digits of all columns have at most `h` bits. -/
def colsCheck (P : Params) : List ℕ → Bool
  | [] => true
  | x :: xs => (Nat.blt x (2 ^ (P.w * 2 ^ P.d)) &&
      Nat.beq (Nat.land x (ones P * (2 ^ P.w - 2 ^ P.h))) 0) && colsCheck P xs

/-- The conditions on the sizes. -/
def sizeCheck (P : Params) (len : ℕ) : Bool :=
  Nat.ble 1 P.w && (Nat.ble P.c (2 ^ P.h) && (Nat.ble P.h P.w && (Nat.ble (P.t + 1) P.w &&
    (Nat.ble ((2 ^ P.d + 2) * 2 ^ P.t) P.G &&
    Nat.blt (2 * len * 2 ^ P.h * 2 ^ P.h + P.vmax + 2 ^ (P.t + 1) + P.G) (2 ^ P.w)))))

section Digits

open Finset

theorem sum_digits (w x D : ℕ) :
    ∑ i ∈ range D, x / 2 ^ (w * i) % 2 ^ w * 2 ^ (w * i) = x % 2 ^ (w * D) := by
  induction D with
  | zero => simp [Nat.mod_one]
  | succ D ih =>
    rw [sum_range_succ, ih]
    simp only [pow_mul]
    rw [Nat.mod_pow_succ]
    ring

/-- Digits are unique. -/
theorem digits_unique {w D : ℕ} {a b : ℕ → ℕ} (ha : ∀ k < D, a k < 2 ^ w)
    (hb : ∀ k < D, b k < 2 ^ w)
    (h : ∑ k ∈ range D, a k * 2 ^ (w * k) = ∑ k ∈ range D, b k * 2 ^ (w * k)) :
    ∀ k < D, a k = b k := by
  induction D with
  | zero => intro k hk; omega
  | succ D ih =>
    have bound : ∀ (f : ℕ → ℕ) (n : ℕ), (∀ k < n, f k < 2 ^ w) →
        ∑ k ∈ range n, f k * 2 ^ (w * k) < 2 ^ (w * n) := by
      intro f n hf
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [sum_range_succ, mul_add, mul_one, pow_add]
        have h1 := ihn fun k hk => hf k (by omega)
        have h2 := hf n (by omega)
        nlinarith [Nat.pos_of_ne_zero (pow_ne_zero (w * n) two_ne_zero)]
    have h1 := bound a D fun k hk => ha k (by omega)
    have h2 := bound b D fun k hk => hb k (by omega)
    rw [sum_range_succ, sum_range_succ] at h
    have h3 : a D = b D := by
      have h4 := congrArg (· / 2 ^ (w * D)) h
      rwa [Nat.add_mul_div_right _ _ (by positivity), Nat.add_mul_div_right _ _ (by positivity),
        Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2, zero_add, zero_add] at h4
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h4 | h4
    · refine ih (fun k hk => ha k (by omega)) (fun k hk => hb k (by omega)) ?_ k h4
      rw [h3] at h
      omega
    · rw [h4, h3]

theorem sum_digits_eq {w D x : ℕ} (hx : x < 2 ^ (w * D)) :
    ∑ i ∈ range D, x / 2 ^ (w * i) % 2 ^ w * 2 ^ (w * i) = x := by
  rw [sum_digits, Nat.mod_eq_of_lt hx]

theorem repunit_eq {w : ℕ} (hw : 1 ≤ w) (D : ℕ) :
    (2 ^ (w * D) - 1) / (2 ^ w - 1) = ∑ k ∈ range D, 2 ^ (w * k) := by
  have h1 : 2 ≤ 2 ^ w := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  simp only [pow_mul 2 w]
  exact (Nat.geomSum_eq h1 _).symm

theorem sum_lt_pow {w : ℕ} (a : ℕ → ℕ) (n : ℕ) (ha : ∀ k < n, a k < 2 ^ w) :
    ∑ k ∈ range n, a k * 2 ^ (w * k) < 2 ^ (w * n) := by
  induction n with
  | zero => simp
  | succ n ihn =>
    rw [sum_range_succ, mul_add, mul_one, pow_add]
    have h1 := ihn fun k hk => ha k (by omega)
    have h2 := ha n (by omega)
    nlinarith [Nat.pos_of_ne_zero (pow_ne_zero (w * n) two_ne_zero)]

/-- A mask that finds the digits with more than `t` bits. -/
theorem digit_lt_of_mask {w t D x : ℕ} (hw : 1 ≤ w) (ht : t ≤ w)
    (h : Nat.land x ((2 ^ (w * D) - 1) / (2 ^ w - 1) * (2 ^ w - 2 ^ t)) = 0) {k : ℕ} (hk : k < D) :
    x / 2 ^ (w * k) % 2 ^ w < 2 ^ t := by
  obtain ⟨M, hM⟩ : ∃ M, M = (2 ^ (w * D) - 1) / (2 ^ w - 1) * (2 ^ w - 2 ^ t) := ⟨_, rfl⟩
  have hc : 2 ^ w - 2 ^ t < 2 ^ w :=
    Nat.sub_lt (by positivity) (by positivity)
  have h1 : M = ∑ k ∈ range D, (2 ^ w - 2 ^ t) * 2 ^ (w * k) := by
    rw [hM, repunit_eq hw, sum_mul]
    exact sum_congr rfl fun k _ => mul_comm _ _
  have h2 : M < 2 ^ (w * D) := by
    rw [h1]
    exact sum_lt_pow _ D fun _ _ => hc
  have h3 : M / 2 ^ (w * k) % 2 ^ w = 2 ^ w - 2 ^ t := by
    refine digits_unique (a := fun k => M / 2 ^ (w * k) % 2 ^ w) (b := fun _ => 2 ^ w - 2 ^ t)
      (fun _ _ => Nat.mod_lt _ (by positivity)) (fun _ _ => hc) ?_ k hk
    rw [sum_digits_eq h2, ← h1]
  apply Nat.lt_pow_two_of_testBit
  intro j hj
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hjw : j < w
  · have h4 : (x &&& M).testBit (j + w * k) = false := by
      have h5 : x &&& M = 0 := by rw [hM]; exact h
      rw [h5, Nat.zero_testBit]
    have h6 : M.testBit (j + w * k) = true := by
      have h7 : (M / 2 ^ (w * k) % 2 ^ w).testBit j = true := by
        have h8 : 2 ^ w - 2 ^ t = 2 ^ t * (2 ^ (w - t) - 1) := by
          rw [Nat.mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' ht]
        rw [h3, h8, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one]
        simp only [ge_iff_le, Bool.and_eq_true, decide_eq_true_eq]
        omega
      rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Bool.and_eq_true] at h7
      exact h7.2
    rw [Nat.testBit_and, h6, Bool.and_true] at h4
    simp [h4]
  · simp [hjw]

end Digits

section Packed

open Finset

/-- The shifted entry of the factor in row `i`. -/
def entry (P : Params) (x i : ℕ) : ℕ := x / 2 ^ (P.w * i) % 2 ^ P.w

theorem colsCheck_mem {P : Params} (hw : 1 ≤ P.w) (hh : P.h ≤ P.w) {cols : List ℕ}
    (h : colsCheck P cols = true) {x : ℕ} (hx : x ∈ cols) :
    x < 2 ^ (P.w * 2 ^ P.d) ∧ ∀ i < 2 ^ P.d, entry P x i < 2 ^ P.h := by
  induction cols with
  | nil => simp at hx
  | cons y ys ih =>
    rw [colsCheck, Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
    rcases List.mem_cons.1 hx with rfl | h1
    · exact ⟨h.1.1, fun i hi => digit_lt_of_mask hw hh h.1.2 hi⟩
    · exact ih h.2 h1

theorem rowMul_eq (P : Params) (i : ℕ) {cols : List ℕ}
    (hx : ∀ x ∈ cols, x < 2 ^ (P.w * 2 ^ P.d)) : rowMul P i cols
      = ∑ k ∈ range (2 ^ P.d),
        (cols.map fun x => entry P x i * entry P x k).sum * 2 ^ (P.w * k) := by
  induction cols with
  | nil => simp [rowMul]
  | cons x xs ih =>
    rw [rowMul, ih fun y hy => hx y (List.mem_cons_of_mem _ hy)]
    simp only [List.map_cons, List.sum_cons, add_mul, sum_add_distrib]
    congr 1
    have h1 : x / 2 ^ (P.w * i) % 2 ^ P.w * x
        = entry P x i * ∑ k ∈ range (2 ^ P.d), x / 2 ^ (P.w * k) % 2 ^ P.w * 2 ^ (P.w * k) := by
      rw [sum_digits_eq (hx x (by simp))]
      rfl
    rw [h1, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    unfold entry
    ring

theorem rowSum_eq (P : Params) (i : ℕ) (cols : List ℕ) :
    rowSum P i cols = (cols.map fun x => entry P x i).sum := by
  induction cols with
  | nil => rfl
  | cons x xs ih => rw [rowSum, ih, List.map_cons, List.sum_cons]; rfl

theorem colSum_eq (P : Params) {cols : List ℕ} (hx : ∀ x ∈ cols, x < 2 ^ (P.w * 2 ^ P.d)) :
    colSum cols
      = ∑ k ∈ range (2 ^ P.d), (cols.map fun x => entry P x k).sum * 2 ^ (P.w * k) := by
  induction cols with
  | nil => simp [colSum]
  | cons x xs ih =>
    rw [colSum, ih fun y hy => hx y (List.mem_cons_of_mem _ hy)]
    simp only [List.map_cons, List.sum_cons, add_mul, sum_add_distrib]
    congr 1
    exact (sum_digits_eq (hx x (by simp))).symm

theorem ones_eq (P : Params) (hw : 1 ≤ P.w) : ones P = ∑ k ∈ range (2 ^ P.d), 2 ^ (P.w * k) :=
  repunit_eq hw _

/-- The value in column `k` of the positive parts of a sparse row. -/
def posAt (r : List (ℕ × ℕ × ℕ)) (k : ℕ) : ℕ := (r.map fun y => if y.1 = k then y.2.1 else 0).sum

/-- The value in column `k` of the negative parts of a sparse row. -/
def negAt (r : List (ℕ × ℕ × ℕ)) (k : ℕ) : ℕ := (r.map fun y => if y.1 = k then y.2.2 else 0).sum

theorem packPos_cons (P : Params) (y : ℕ × ℕ × ℕ) (l : List (ℕ × ℕ × ℕ)) :
    packPos P (y :: l) = P.S * y.2.1 * 2 ^ (P.w * y.1) + packPos P l := by
  rw [packPos, mul_comm]

theorem packNeg_cons (P : Params) (y : ℕ × ℕ × ℕ) (l : List (ℕ × ℕ × ℕ)) :
    packNeg P (y :: l) = P.S * y.2.2 * 2 ^ (P.w * y.1) + packNeg P l := by
  rw [packNeg, mul_comm]

theorem packPos_eq (P : Params) {r : List (ℕ × ℕ × ℕ)} (hr : rowRange (2 ^ P.d) r = true) :
    packPos P r = ∑ k ∈ range (2 ^ P.d), P.S * posAt r k * 2 ^ (P.w * k) := by
  induction r with
  | nil => simp [packPos, posAt]
  | cons y l ih =>
    rw [rowRange, Bool.and_eq_true, Nat.blt_eq] at hr
    simp only [packPos_cons, ih hr.2, posAt, List.map_cons, List.sum_cons, mul_add, add_mul,
      sum_add_distrib]
    congr 1
    rw [sum_eq_single y.1]
    · simp
    · intro k _ hk
      simp [hk.symm]
    · intro h
      exact absurd (mem_range.2 hr.1) h

theorem packNeg_eq (P : Params) {r : List (ℕ × ℕ × ℕ)} (hr : rowRange (2 ^ P.d) r = true) :
    packNeg P r = ∑ k ∈ range (2 ^ P.d), P.S * negAt r k * 2 ^ (P.w * k) := by
  induction r with
  | nil => simp [packNeg, negAt]
  | cons y l ih =>
    rw [rowRange, Bool.and_eq_true, Nat.blt_eq] at hr
    simp only [packNeg_cons, ih hr.2, negAt, List.map_cons, List.sum_cons, mul_add, add_mul,
      sum_add_distrib]
    congr 1
    rw [sum_eq_single y.1]
    · simp
    · intro k _ hk
      simp [hk.symm]
    · intro h
      exact absurd (mem_range.2 hr.1) h

theorem at_le_bound (r : List (ℕ × ℕ × ℕ)) (k : ℕ) : posAt r k + negAt r k ≤ rowBound r := by
  induction r with
  | nil => simp [posAt, negAt, rowBound]
  | cons y l ih =>
    simp only [posAt, negAt, rowBound, List.map_cons, List.sum_cons] at ih ⊢
    split_ifs <;> omega

theorem list_sum_le {α : Type*} (l : List α) (f : α → ℕ) (b : ℕ) (h : ∀ x ∈ l, f x ≤ b) :
    (l.map f).sum ≤ l.length * b := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, add_mul, one_mul]
    have h1 := h x (by simp)
    have h2 := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    omega

end Packed

section Sound

open Finset

/-- The value `p - q` in column `k` of a sparse row. -/
def valueAt (r : List (ℕ × ℕ × ℕ)) (k : ℕ) : ℤ :=
  (r.map fun y => if y.1 = k then (y.2.1 : ℤ) - y.2.2 else 0).sum

theorem valueAt_eq (r : List (ℕ × ℕ × ℕ)) (k : ℕ) :
    valueAt r k = (posAt r k : ℤ) - negAt r k := by
  induction r with
  | nil => simp [valueAt, posAt, negAt]
  | cons y l ih =>
    simp only [valueAt, posAt, negAt, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    split_ifs <;> push_cast <;> ring

/-- The entry `(i, k)` of `L Lᵀ`. -/
def gramAt (P : Params) (cols : List ℕ) (i k : ℕ) : ℤ :=
  (cols.map fun x => ((entry P x i : ℤ) - P.c) * ((entry P x k : ℤ) - P.c)).sum

theorem gramAt_eq (P : Params) (cols : List ℕ) (i k : ℕ) : gramAt P cols i k
    = ((cols.map fun x => entry P x i * entry P x k).sum : ℕ) + cols.length * P.c * P.c
      - P.c * ((cols.map fun x => entry P x k).sum : ℕ) - P.c *
          ((cols.map fun x => entry P x i).sum : ℕ) := by
  induction cols with
  | nil => simp [gramAt]
  | cons x xs ih =>
    simp only [gramAt, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    rw [ih]
    push_cast
    ring

/-- A row that passes the test is diagonally dominant after subtraction of `L Lᵀ`. -/
theorem rowCheck_sound {P : Params} {cols : List ℕ} {r : List (ℕ × ℕ × ℕ)} {i : ℕ}
    (hP : sizeCheck P cols.length = true) (hcols : colsCheck P cols = true)
    (h : rowCheck P cols r i = true) (hi : i < 2 ^ P.d) :
    ∑ k ∈ range (2 ^ P.d), |P.S * valueAt r k - gramAt P cols i k|
      ≤ 2 * (P.S * valueAt r i - gramAt P cols i i) := by
  simp only [sizeCheck, rowCheck, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at hP h
  obtain ⟨hw, hc, hhw, htw, hG, hX⟩ := hP
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hmem := fun x hx => colsCheck_mem hw hhw hcols (x := x) hx
  have hlt' : ∀ x ∈ cols, x < 2 ^ (P.w * 2 ^ P.d) := fun x hx => (hmem x hx).1
  obtain ⟨q, hq⟩ : ∃ q, q = lhs P cols r i - rhs P cols r i := ⟨_, rfl⟩
  rw [← hq] at h2
  have h5 : lhs P cols r i = rhs P cols r i + q := by omega
  have hbound : ∀ k < 2 ^ P.d, (cols.map fun x => entry P x i * entry P x k).sum
      ≤ cols.length * (2 ^ P.h * 2 ^ P.h) := fun k hk =>
    list_sum_le _ _ _ fun x hx =>
      Nat.mul_le_mul ((hmem x hx).2 i hi).le ((hmem x hx).2 k hk).le
  have hbound' : ∀ k < 2 ^ P.d, P.c * (cols.map fun x => entry P x k).sum
      ≤ cols.length * (2 ^ P.h * 2 ^ P.h) := fun k hk => by
    have h6 := list_sum_le cols (fun x => entry P x k) (2 ^ P.h) fun x hx =>
      ((hmem x hx).2 k hk).le
    calc _ ≤ 2 ^ P.h * (cols.length * 2 ^ P.h) := Nat.mul_le_mul hc h6
      _ = _ := by ring
  have hcc : cols.length * P.c * P.c ≤ cols.length * (2 ^ P.h * 2 ^ P.h) := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hc hc)
  have hv : ∀ k, P.S * posAt r k + P.S * negAt r k ≤ P.vmax := fun k => by
    rw [← mul_add]
    exact (Nat.mul_le_mul_left _ (at_le_bound r k)).trans h3
  have hX' : 2 * (cols.length * (2 ^ P.h * 2 ^ P.h)) + P.vmax + 2 ^ (P.t + 1) + P.G
      < 2 ^ P.w := by
    calc _ = 2 * cols.length * 2 ^ P.h * 2 ^ P.h + P.vmax + 2 ^ (P.t + 1) + P.G := by ring
      _ < _ := hX
  have ht2 : 2 ^ (P.t + 1) = 2 * 2 ^ P.t := by rw [pow_succ]; ring
  let a : ℕ → ℕ := fun k => (cols.map fun x => entry P x i * entry P x k).sum
    + (cols.length * P.c * P.c + 2 ^ P.t) + P.S * negAt r k + (if k = i then P.G else 0)
  let b : ℕ → ℕ := fun k => P.c * (cols.map fun x => entry P x k).sum
    + P.c * (cols.map fun x => entry P x i).sum + P.S * posAt r k
  let e : ℕ → ℕ := fun k => q / 2 ^ (P.w * k) % 2 ^ P.w
  have ha : ∀ k < 2 ^ P.d, a k < 2 ^ P.w := fun k hk => by
    have h6 := hbound k hk
    have h7 := hv k
    change _ + _ + _ + (if k = i then P.G else 0) < _
    split_ifs <;> omega
  have hL : lhs P cols r i = ∑ k ∈ range (2 ^ P.d), a k * 2 ^ (P.w * k) := by
    have h6 : P.G * 2 ^ (P.w * i)
        = ∑ k ∈ range (2 ^ P.d), (if k = i then P.G else 0) * 2 ^ (P.w * k) := by
      rw [sum_eq_single i]
      · rw [ite_eq_left rfl]
      · intro k _ hk
        rw [ite_eq_right hk, zero_mul]
      · intro h7
        exact absurd (mem_range.2 hi) h7
    unfold lhs
    rw [rowMul_eq P i hlt', ones_eq P hw, packNeg_eq P h4, h6, mul_sum, ← sum_add_distrib,
      ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by simp only [a]; ring
  have hR : rhs P cols r i = ∑ k ∈ range (2 ^ P.d), b k * 2 ^ (P.w * k) := by
    unfold rhs
    rw [colSum_eq P hlt', rowSum_eq, ones_eq P hw, packPos_eq P h4, mul_sum, mul_sum,
      ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by simp only [b]; ring
  have hlt := sum_lt_pow a _ ha
  have hQ : q = ∑ k ∈ range (2 ^ P.d), e k * 2 ^ (P.w * k) := by
    refine (sum_digits_eq ?_).symm
    rw [← hL] at hlt
    omega
  have he : ∀ k < 2 ^ P.d, e k < 2 ^ (P.t + 1) := fun k hk => digit_lt_of_mask hw htw h2 hk
  have key : ∀ k < 2 ^ P.d, a k = b k + e k := by
    refine digits_unique ha (fun k hk => ?_) ?_
    · have h6 := hbound' k hk
      have h7 := hbound' i hi
      have h8 := hv k
      have h9 := he k hk
      change _ + _ + _ + _ < _
      omega
    · rw [← hL, h5, hR, hQ, ← sum_add_distrib]
      exact sum_congr rfl fun k _ => by ring
  have key' : ∀ k < 2 ^ P.d, (P.S * valueAt r k - gramAt P cols i k : ℤ)
      = 2 ^ P.t + (if k = i then (P.G : ℤ) else 0) - e k := by
    intro k hk
    have h6 := congrArg (Nat.cast : ℕ → ℤ) (key k hk)
    simp only [a, b] at h6
    rw [valueAt_eq, gramAt_eq]
    generalize (cols.map fun x => entry P x i * entry P x k).sum = s1 at h6 ⊢
    generalize (cols.map fun x => entry P x k).sum = s2 at h6 ⊢
    generalize (cols.map fun x => entry P x i).sum = s3 at h6 ⊢
    push_cast at h6 ⊢
    linear_combination -h6
  have h6 : ∀ k ∈ range (2 ^ P.d), |(P.S * valueAt r k - gramAt P cols i k : ℤ)|
      ≤ 2 ^ P.t + (if k = i then (P.G : ℤ) else 0) := by
    intro k hk
    have h7 := he k (mem_range.1 hk)
    rw [ht2] at h7
    have h8 : (e k : ℤ) < 2 * 2 ^ P.t := by exact_mod_cast h7
    have h9 : (0 : ℤ) ≤ e k := Int.natCast_nonneg _
    have h10 : (0 : ℤ) ≤ if k = i then (P.G : ℤ) else 0 := by
      split_ifs
      · exact Int.natCast_nonneg _
      · exact le_rfl
    rw [key' k (mem_range.1 hk), abs_le]
    constructor <;> linarith
  refine (sum_le_sum h6).trans ?_
  rw [key' i hi, ite_eq_left rfl, sum_add_distrib, sum_const, card_range, sum_ite_eq' _ i,
    ite_eq_left (mem_range.2 hi), nsmul_eq_mul]
  have h7 := he i hi
  rw [ht2] at h7
  have h8 : (e i : ℤ) < 2 * 2 ^ P.t := by exact_mod_cast h7
  have h9 : ((2 ^ P.d + 2) * 2 ^ P.t : ℤ) ≤ P.G := by exact_mod_cast hG
  push_cast
  linarith

/-- A symmetric matrix that differs from a Gram matrix by a diagonally dominant matrix has a
nonnegative quadratic form. -/
theorem quadratic_nonneg_of_dominant {ι : Type*} [Fintype ι] [DecidableEq ι] {B G : ι → ι → ℝ}
    {S : ℝ} (hS : 0 < S) (hB : ∀ i k, B i k = B k i) (hG : ∀ i k, G i k = G k i)
    (hG' : ∀ x : ι → ℝ, 0 ≤ ∑ i, ∑ k, G i k * x i * x k)
    (h : ∀ i, ∑ k, |S * B i k - G i k| ≤ 2 * (S * B i i - G i i)) (x : ι → ℝ) :
    0 ≤ ∑ i, ∑ k, B i k * x i * x k := by
  let R : ι → ι → ℝ := fun i k => S * B i k - G i k
  have h1 : 0 ≤ ∑ i, ∑ k, R i k * x i * x k := by
    have h2 : ∀ i k, (if i = k then 2 * R i i * x i ^ 2 else 0)
        - |R i k| * (x i ^ 2 + x k ^ 2) / 2 ≤ R i k * x i * x k := by
      intro i k
      have h3 := abs_le.1 (le_refl |R i k|)
      by_cases hik : i = k
      · subst hik
        rw [ite_eq_left rfl]
        have h4 := le_abs_self (R i i)
        have h5 := mul_le_mul_of_nonneg_right h4 (sq_nonneg (x i))
        have h6 : 0 ≤ R i i := by
          have h7 := single_le_sum (f := fun k => |S * B i k - G i k|) (fun _ _ => abs_nonneg _)
            (mem_univ i)
          have h8 := (abs_nonneg _).trans (h7.trans (h i))
          change 0 ≤ S * B i i - G i i
          linarith
        rw [abs_of_nonneg h6]
        nlinarith
      · rw [ite_eq_right hik, zero_sub]
        have h4 : -(|R i k| * (x i ^ 2 + x k ^ 2) / 2) ≤ -(|R i k| * |x i * x k|) := by
          have h5 : |x i * x k| ≤ (x i ^ 2 + x k ^ 2) / 2 := by
            rw [abs_le]
            constructor <;> nlinarith [sq_nonneg (x i + x k), sq_nonneg (x i - x k)]
          have h6 := mul_le_mul_of_nonneg_left h5 (abs_nonneg (R i k))
          linarith
        refine h4.trans ?_
        rw [← abs_mul, mul_assoc]
        exact neg_abs_le _
    refine le_trans ?_ (sum_le_sum fun i _ => sum_le_sum fun k _ => h2 i k)
    simp only [sum_sub_distrib]
    have h3 : ∑ i, ∑ k, |R i k| * (x i ^ 2 + x k ^ 2) / 2 = ∑ i, (∑ k, |R i k|) * x i ^ 2 := by
      have h4 : ∑ i, ∑ k, |R i k| * x k ^ 2 = ∑ i, ∑ k, |R i k| * x i ^ 2 := by
        rw [sum_comm]
        refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
        have h5 : R k i = R i k := by
          change S * B k i - G k i = S * B i k - G i k
          rw [hB k i, hG k i]
        rw [h5]
      have h5 : ∀ i k, |R i k| * (x i ^ 2 + x k ^ 2) / 2
          = (|R i k| * x i ^ 2) / 2 + (|R i k| * x k ^ 2) / 2 := fun i k => by ring
      simp only [h5, sum_add_distrib, ← sum_div, h4, sum_mul]
      ring
    rw [h3, ← sum_sub_distrib]
    refine sum_nonneg fun i _ => ?_
    simp only [sum_ite_eq, mem_univ, ite_true]
    rw [← sub_mul]
    exact mul_nonneg (sub_nonneg.2 (h i)) (sq_nonneg _)
  have h2 : S * ∑ i, ∑ k, B i k * x i * x k
      = ∑ i, ∑ k, R i k * x i * x k + ∑ i, ∑ k, G i k * x i * x k := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by simp only [R]; ring
  have h3 : 0 ≤ S * ∑ i, ∑ k, B i k * x i * x k := h2 ▸ add_nonneg h1 (hG' x)
  exact nonneg_of_mul_nonneg_right h3 hS

theorem gramAt_quadratic {n : ℕ} (P : Params) (cols : List ℕ) (x : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ k : Fin n, (gramAt P cols i k : ℝ) * x i * x k := by
  induction cols with
  | nil => simp [gramAt]
  | cons y ys ih =>
    have h1 : ∀ i k : Fin n, (gramAt P (y :: ys) i k : ℝ) * x i * x k
        = (((entry P y i : ℝ) - P.c) * x i) * (((entry P y k : ℝ) - P.c) * x k)
          + (gramAt P ys i k : ℝ) * x i * x k := fun i k => by
      simp only [gramAt, List.map_cons, List.sum_cons]
      push_cast
      ring
    simp only [h1, sum_add_distrib]
    rw [← sum_mul_sum]
    exact add_nonneg (mul_self_nonneg _) ih

theorem gramAt_symm (P : Params) (cols : List ℕ) (i k : ℕ) :
    gramAt P cols i k = gramAt P cols k i := by
  unfold gramAt
  simp only [mul_comm]

theorem blockCheck_row {P : Params} {cols : List ℕ} {ent : ℕ → List (ℕ × ℕ × ℕ)} {lo len : ℕ}
    (h : blockCheck P cols ent lo len = true) {i : ℕ} (h1 : lo ≤ i) (h2 : i < lo + len) :
    rowCheck P cols (ent i) i = true := by
  induction len with
  | zero => omega
  | succ len ih =>
    rw [blockCheck, Bool.and_eq_true] at h
    by_cases h3 : i = lo + len
    · rw [h3]
      exact h.1
    · exact ih h.2 (by omega)

/-- **Soundness of the certificates.** If all rows pass the test, then the quadratic form of the
symmetric sparse matrix is nonnegative. -/
theorem certificate_sound {P : Params} {cols : List ℕ} {ent : ℕ → List (ℕ × ℕ × ℕ)} {n : ℕ}
    (hS : 0 < P.S) (hn : n ≤ 2 ^ P.d) (hP : sizeCheck P cols.length = true)
    (hcols : colsCheck P cols = true) (h : ∀ i < n, rowCheck P cols (ent i) i = true)
        {B : Fin n → Fin n → ℝ}
    (hB : ∀ i k, B i k = (valueAt (ent i) k : ℝ)) (hsymm : ∀ i k, B i k = B k i)
    (x : Fin n → ℝ) : 0 ≤ ∑ i, ∑ k, B i k * x i * x k := by
  refine quadratic_nonneg_of_dominant (S := P.S)
    (G := fun i k : Fin n => (gramAt P cols i k : ℝ))
    (Nat.cast_pos.2 hS) hsymm (fun i k => by rw [gramAt_symm]) (gramAt_quadratic P cols)
    (fun i => ?_) x
  have h1 := rowCheck_sound hP hcols (h i i.2) (i.2.trans_le hn)
  have h2 : ∑ k : Fin n, |(P.S * valueAt (ent i) k - gramAt P cols i k : ℤ)|
      ≤ ∑ k ∈ range (2 ^ P.d), |(P.S * valueAt (ent i) k - gramAt P cols i k : ℤ)| := by
    rw [← sum_range fun k => |(P.S * valueAt (ent i) k - gramAt P cols i k : ℤ)|]
    exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hn) fun _ _ _ => abs_nonneg _
  have h3 : ((∑ k : Fin n, |(P.S * valueAt (ent i) k - gramAt P cols i k : ℤ)| : ℤ) : ℝ)
      ≤ ((2 * (P.S * valueAt (ent i) i - gramAt P cols i i) : ℤ) : ℝ) :=
    Int.cast_le.2 (h2.trans h1)
  simp only [hB]
  push_cast at h3
  exact h3

end Sound

end SignFloor.Certificate
