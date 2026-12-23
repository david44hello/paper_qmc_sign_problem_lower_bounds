/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SignFloor.Certificate.Checker

/-!
# An evaluation order for the certificate test

The functions here agree with the ones of the checker. They evaluate every large number once before
it is used, and they are written with recursors and with the basic functions on natural numbers.
The columns of the factor are lower triangular and are stored without the gaps between the digits.
-/

@[expose] public section

namespace SignFloor.Certificate

noncomputable section

/-- Evaluate `x` before it is passed on. -/
def force {α : Type} (x : ℕ) (k : ℕ → α) : α := Nat.rec (k 0) (fun v _ => k (Nat.succ v)) x

theorem force_eq {α : Type} (x : ℕ) (k : ℕ → α) : force x k = k x := by
  cases x <;> rfl

/-- Move digits of `h` bits to distances of `w` bits, first the halves of the number, then the
quarters, and so on. No property of this function is used. -/
def spread (h w D : ℕ) (d : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun x => x)
    (fun b ih x =>
      force (Nat.land x (Nat.mul (Nat.sub (Nat.pow 2 (Nat.mul h (Nat.pow 2 b))) 1)
        (Nat.div (Nat.sub (Nat.pow 2 (Nat.mul w D)) 1)
          (Nat.sub (Nat.pow 2 (Nat.mul w (Nat.pow 2 (Nat.succ b)))) 1)))) fun a =>
      force (Nat.add a (Nat.mul (Nat.sub x a)
        (Nat.pow 2 (Nat.mul (Nat.sub w h) (Nat.pow 2 b))))) ih) d

/-- The column `j` with its digits above the diagonal equal to `c`. -/
def column (h w d c j x : ℕ) : ℕ :=
  Nat.add (Nat.mul (spread h w (Nat.pow 2 d) d x) (Nat.pow 2 (Nat.mul w j)))
    (Nat.mul (Nat.div (Nat.sub (Nat.pow 2 (Nat.mul w j)) 1) (Nat.sub (Nat.pow 2 w) 1)) c)

/-- All columns from the stored numbers. -/
def columns (h w d c : ℕ) : List ℕ → ℕ → List ℕ :=
  List.rec (motive := fun _ => ℕ → List ℕ) (fun _ => [])
    (fun x _ ih j => column h w d c j x :: ih (Nat.succ j))

/-- A number of `64` bits that is written below the digits of a column. Without it the evaluated
columns would agree in their last bits, and look-ups of evaluated terms would be slow. -/
def tagged (j y : ℕ) : ℕ :=
  Nat.add (Nat.mul y 18446744073709551616) (Nat.mod (Nat.succ j) 18446744073709551616)

/-- Remove the tag. -/
def untag (z : ℕ) : ℕ := Nat.shiftRight z 64

theorem untag_tagged (j y : ℕ) : untag (tagged j y) = y := by
  change (y * 18446744073709551616 + (j + 1) % 18446744073709551616) >>> 64 = y
  rw [Nat.shiftRight_eq_div_pow]
  omega

/-- One digit of a column with a tag: `s` is the position of the digit, `m` the largest digit. -/
def digit (s m z : ℕ) : ℕ := Nat.land (Nat.shiftRight z s) m

theorem digit_eq (w i z : ℕ) :
    digit (Nat.add 64 (Nat.mul w i)) (Nat.sub (2 ^ w) 1) z = untag z / 2 ^ (w * i) % 2 ^ w := by
  change (z >>> (64 + w * i)) &&& (2 ^ w - 1) = (z >>> 64) / 2 ^ (w * i) % 2 ^ w
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow (z >>> 64)]

/-- All columns with tags. -/
def tagAll : List ℕ → ℕ → List ℕ
  | [], _ => []
  | y :: ys, j => tagged j y :: tagAll ys (Nat.succ j)

/-- Pass on all columns with tags after their evaluation. -/
def withColumns (h w d c : ℕ) (xs : List ℕ) : ℕ → (List ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => ℕ → (List ℕ → Bool) → Bool) (fun _ k => k [])
    (fun x _ ih j k => force (tagged j (column h w d c j x)) fun y => force (Nat.succ j) fun j' =>
      ih j' fun ys => k (y :: ys)) xs

theorem withColumns_cons (h w d c x : ℕ) (xs : List ℕ) (j : ℕ) (k : List ℕ → Bool) :
    withColumns h w d c (x :: xs) j k = force (tagged j (column h w d c j x)) fun y =>
      force (Nat.succ j) fun j' => withColumns h w d c xs j' fun ys => k (y :: ys) := rfl

theorem columns_cons (h w d c x : ℕ) (xs : List ℕ) (j : ℕ) : columns h w d c (x :: xs) j
    = column h w d c j x :: columns h w d c xs (Nat.succ j) := rfl

theorem withColumns_eq (h w d c : ℕ) (xs : List ℕ) (j : ℕ) (k : List ℕ → Bool) :
    withColumns h w d c xs j k = k (tagAll (columns h w d c xs j) j) := by
  induction xs generalizing j k with
  | nil => rfl
  | cons x xs ih => rw [withColumns_cons, force_eq, force_eq, ih, columns_cons, tagAll]

/-- `rowMul`, `rowSum` and `colSum` with basic functions, for columns with tags. The large factor of
a product comes first, because some kernels multiply much faster in this order. -/
def rowMulFast (s m : ℕ) (ys : List ℕ) : ℕ :=
  List.rec 0 (fun y _ ih => Nat.add (Nat.mul (untag y) (digit s m y)) ih) ys

/-- The sum of a row. -/
def rowSumFast (s m : ℕ) (ys : List ℕ) : ℕ :=
  List.rec 0 (fun y _ ih => Nat.add (digit s m y) ih) ys

/-- The sum of a list. -/
def colSumFast (ys : List ℕ) : ℕ := List.rec 0 (fun y _ ih => Nat.add (untag y) ih) ys

/-- The length of a list. -/
def lengthFast (ys : List ℕ) : ℕ := List.rec 0 (fun _ _ ih => Nat.succ ih) ys

theorem rowMulFast_eq (P : Params) (i : ℕ) (ys : List ℕ) (j : ℕ) :
    rowMulFast (Nat.add 64 (Nat.mul P.w i)) (Nat.sub (2 ^ P.w) 1) (tagAll ys j)
      = rowMul P i ys := by
  induction ys generalizing j with
  | nil => rfl
  | cons y ys ih =>
    have h1 : rowMulFast (Nat.add 64 (Nat.mul P.w i)) (Nat.sub (2 ^ P.w) 1) (tagAll (y :: ys) j)
        = untag (tagged j y)
            * digit (Nat.add 64 (Nat.mul P.w i)) (Nat.sub (2 ^ P.w) 1) (tagged j y)
          + rowMulFast (Nat.add 64 (Nat.mul P.w i)) (Nat.sub (2 ^ P.w) 1)
            (tagAll ys (Nat.succ j)) := rfl
    rw [h1, digit_eq, untag_tagged, ih, rowMul, mul_comm y]

theorem rowSumFast_eq (P : Params) (i : ℕ) (ys : List ℕ) (j : ℕ) :
    rowSumFast (Nat.add 64 (Nat.mul P.w i)) (Nat.sub (2 ^ P.w) 1) (tagAll ys j)
      = rowSum P i ys := by
  induction ys generalizing j with
  | nil => rfl
  | cons y ys ih =>
    have h1 : rowSumFast (Nat.add 64 (Nat.mul P.w i)) (Nat.sub (2 ^ P.w) 1) (tagAll (y :: ys) j)
        = digit (Nat.add 64 (Nat.mul P.w i)) (Nat.sub (2 ^ P.w) 1) (tagged j y)
          + rowSumFast (Nat.add 64 (Nat.mul P.w i)) (Nat.sub (2 ^ P.w) 1)
            (tagAll ys (Nat.succ j)) := rfl
    rw [h1, digit_eq, untag_tagged, ih, rowSum]

theorem colSumFast_eq (ys : List ℕ) (j : ℕ) : colSumFast (tagAll ys j) = colSum ys := by
  induction ys generalizing j with
  | nil => rfl
  | cons y ys ih =>
    have h1 : colSumFast (tagAll (y :: ys) j)
        = untag (tagged j y) + colSumFast (tagAll ys (Nat.succ j)) := rfl
    rw [h1, untag_tagged, ih, colSum]

theorem lengthFast_eq (ys : List ℕ) (j : ℕ) : lengthFast (tagAll ys j) = ys.length := by
  induction ys generalizing j with
  | nil => rfl
  | cons y ys ih =>
    have h1 : lengthFast (tagAll (y :: ys) j) = lengthFast (tagAll ys (Nat.succ j)) + 1 := rfl
    rw [h1, ih, List.length_cons]

/-- `colsCheck` for columns with tags: `B` is the bound and `ma` the mask. -/
def colsFast (B ma : ℕ) (ys : List ℕ) : Bool :=
  List.rec true (fun y _ ih =>
    and (and (Nat.blt (untag y) B) (Nat.beq (Nat.land (untag y) ma) 0)) ih) ys

theorem colsFast_eq (P : Params) (ys : List ℕ) (j : ℕ) :
    colsFast (2 ^ (P.w * 2 ^ P.d)) (ones P * (2 ^ P.w - 2 ^ P.h)) (tagAll ys j)
      = colsCheck P ys := by
  induction ys generalizing j with
  | nil => rfl
  | cons y ys ih =>
    have h1 : colsFast (2 ^ (P.w * 2 ^ P.d)) (ones P * (2 ^ P.w - 2 ^ P.h)) (tagAll (y :: ys) j)
        = ((Nat.blt (untag (tagged j y)) (2 ^ (P.w * 2 ^ P.d))
          && Nat.beq (Nat.land (untag (tagged j y)) (ones P * (2 ^ P.w - 2 ^ P.h))) 0)
          && colsFast (2 ^ (P.w * 2 ^ P.d)) (ones P * (2 ^ P.w - 2 ^ P.h))
            (tagAll ys (Nat.succ j))) := rfl
    rw [h1, untag_tagged, ih, colsCheck]

/-- `rowCheck` with evaluated constants: `W` is the largest digit, `cs` is `c` times the sum of the
columns, `on` has all digits one, `sh` is the shift, `ma` is the mask. -/
def rowCheckFast (P : Params) (W c cs on sh ma : ℕ) (ys : List ℕ) (r : List (ℕ × ℕ × ℕ))
    (i : ℕ) : Bool :=
  force (Nat.add 64 (Nat.mul P.w i)) fun s =>
  force (Nat.add (Nat.add (Nat.add (rowMulFast s W ys) sh) (packNeg P r))
    (Nat.mul (Nat.pow 2 (Nat.mul P.w i)) P.G)) fun a =>
  force (Nat.add (Nat.add cs (Nat.mul on (Nat.mul c (rowSumFast s W ys)))) (packPos P r)) fun b =>
  and (Nat.ble b a) (and (Nat.beq (Nat.land (Nat.sub a b) ma) 0)
    (and (Nat.ble (Nat.mul P.S (rowBound r)) P.vmax) (rowRange (Nat.pow 2 P.d) r)))

theorem rowCheckFast_eq (P : Params) (ys : List ℕ) (r : List (ℕ × ℕ × ℕ)) (i j : ℕ) :
    rowCheckFast P (Nat.sub (2 ^ P.w) 1) P.c (P.c * colSum ys) (ones P)
      ((ys.length * P.c * P.c + 2 ^ P.t) * ones P) (ones P * (2 ^ P.w - 2 ^ (P.t + 1)))
      (tagAll ys j) r i = rowCheck P ys r i := by
  have h1 := rowMulFast_eq P i ys j
  have h2 := rowSumFast_eq P i ys j
  unfold rowCheckFast
  simp only [force_eq]
  change (Nat.ble (P.c * colSum ys
      + ones P * (P.c * rowSumFast (Nat.add 64 (Nat.mul P.w i)) (Nat.sub (2 ^ P.w) 1) (tagAll ys j))
        + packPos P r)
      (rowMulFast (Nat.add 64 (Nat.mul P.w i)) (Nat.sub (2 ^ P.w) 1) (tagAll ys j)
        + (ys.length * P.c * P.c + 2 ^ P.t) * ones P + packNeg P r + 2 ^ (P.w * i) * P.G) &&
    (Nat.beq (Nat.land ((rowMulFast (Nat.add 64 (Nat.mul P.w i)) (Nat.sub (2 ^ P.w) 1) (tagAll ys j)
        + (ys.length * P.c * P.c + 2 ^ P.t) * ones P + packNeg P r + 2 ^ (P.w * i) * P.G)
        - (P.c * colSum ys
          + ones P * (P.c * rowSumFast (Nat.add 64 (Nat.mul P.w i)) (Nat.sub (2 ^ P.w) 1)
            (tagAll ys j))
          + packPos P r)) _) 0 && _)) = _
  rw [h1, h2, mul_comm (ones P), mul_comm (2 ^ (P.w * i)) P.G]
  rfl

/-- The tests for the rows `lo, …, lo + len - 1`. -/
def loop (P : Params) (W c cs on sh ma : ℕ) (ys : List ℕ) (ent : ℕ → List (ℕ × ℕ × ℕ)) (lo : ℕ)
    (len : ℕ) : Bool :=
  Nat.rec true (fun l ih => force (Nat.add lo l) fun i =>
    and (rowCheckFast P W c cs on sh ma ys (ent i) i) ih) len

theorem loop_succ (P : Params) (W c cs on sh ma : ℕ) (ys : List ℕ)
    (ent : ℕ → List (ℕ × ℕ × ℕ)) (lo len : ℕ) :
    loop P W c cs on sh ma ys ent lo (len + 1) = force (Nat.add lo len) fun i =>
      and (rowCheckFast P W c cs on sh ma ys (ent i) i) (loop P W c cs on sh ma ys ent lo len) :=
  rfl

/-- The tests for a block of rows, with evaluated columns and constants. -/
def blockFast (P : Params) (xs : List ℕ) (ent : ℕ → List (ℕ × ℕ × ℕ)) (lo len : ℕ) : Bool :=
  withColumns P.h P.w P.d P.c xs 0 fun ys =>
    force (Nat.sub (Nat.pow 2 P.w) 1) fun W => force P.c fun c =>
    force (Nat.mul P.c (colSumFast ys)) fun cs => force (ones P) fun on =>
    force (Nat.mul (lengthFast ys * P.c * P.c + 2 ^ P.t) (ones P)) fun sh =>
    force (Nat.mul (ones P) (2 ^ P.w - 2 ^ (P.t + 1))) fun ma =>
      loop P W c cs on sh ma ys ent lo len

theorem blockFast_eq (P : Params) (xs : List ℕ) (ent : ℕ → List (ℕ × ℕ × ℕ)) (lo len : ℕ) :
    blockFast P xs ent lo len
      = blockCheck P (columns P.h P.w P.d P.c xs 0) ent lo len := by
  unfold blockFast
  rw [withColumns_eq]
  simp only [force_eq, colSumFast_eq, lengthFast_eq]
  induction len with
  | zero => rfl
  | succ len ih =>
    rw [blockCheck, ← ih, ← rowCheckFast_eq P _ _ _ 0, loop_succ, force_eq]
    rfl

theorem blockFast_row {P : Params} {xs : List ℕ} {ent : ℕ → List (ℕ × ℕ × ℕ)} {lo len : ℕ}
    (h : blockFast P xs ent lo len = true) {i : ℕ} (h1 : lo ≤ i) (h2 : i < lo + len) :
    rowCheck P (columns P.h P.w P.d P.c xs 0) (ent i) i = true := by
  rw [blockFast_eq] at h
  exact blockCheck_row h h1 h2

/-- The tests of the sizes and of all columns, with evaluated columns. -/
def sizesFast (P : Params) (xs : List ℕ) : Bool :=
  withColumns P.h P.w P.d P.c xs 0 fun ys => and (sizeCheck P (lengthFast ys))
    (force (2 ^ (P.w * 2 ^ P.d)) fun B => force (ones P * (2 ^ P.w - 2 ^ P.h)) fun ma =>
      colsFast B ma ys)

theorem sizesFast_eq {P : Params} {xs : List ℕ} (h : sizesFast P xs = true) :
    sizeCheck P (columns P.h P.w P.d P.c xs 0).length = true
      ∧ colsCheck P (columns P.h P.w P.d P.c xs 0) = true := by
  unfold sizesFast at h
  rw [withColumns_eq, lengthFast_eq, force_eq, force_eq, colsFast_eq] at h
  exact Bool.and_eq_true_iff.1 h

end

end SignFloor.Certificate
