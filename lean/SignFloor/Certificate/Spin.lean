/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SignFloor.Certificate.Checker
public import SignFloor.Tensor

/-!
# Integer rows for the Hamiltonians of clusters

A basis state of `m` spins is given by a natural number, whose binary digits are the spins. The
matrix elements of the bonds are integers after multiplication with `40000`.
-/

@[expose] public section

open Matrix

namespace SignFloor.Certificate

section Bits

variable {m : ℕ}

/-- The basis state with the binary digits of `x`. -/
def state (m x : ℕ) : Config (Fin m) := fun p => if x.testBit p then 1 else 0

theorem state_injective {x y : ℕ} (hx : x < 2 ^ m) (hy : y < 2 ^ m)
    (h : state m x = state m y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro p
  by_cases hp : p < m
  · have h1 := congrFun h ⟨p, hp⟩
    unfold state at h1
    cases h2 : x.testBit p <;> cases h3 : y.testBit p <;> simp_all
  · have h1 : 2 ^ m ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (hx.trans_le h1), Nat.testBit_lt_two_pow (hy.trans_le h1)]

theorem state_surjective (s : Config (Fin m)) : ∃ x < 2 ^ m, state m x = s := by
  have h1 : Function.Injective fun x : Fin (2 ^ m) => state m x := fun x y h =>
    Fin.ext (state_injective x.2 y.2 h)
  have h2 : Function.Bijective fun x : Fin (2 ^ m) => state m x :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨h1, by simp⟩
  obtain ⟨x, hx⟩ := h2.2 s
  exact ⟨x, x.2, hx⟩

/-- The state in which the spins `t` and `h` are reversed. -/
def flipTwo (t h : Fin m) (s : Config (Fin m)) : Config (Fin m) :=
  fun k => if k = t ∨ k = h then s k + 1 else s k

theorem state_xor {t h : Fin m} (hth : t ≠ h) (x : ℕ) :
    state m (x ^^^ (2 ^ (t : ℕ) ^^^ 2 ^ (h : ℕ))) = flipTwo t h (state m x) := by
  funext k
  unfold state flipTwo
  rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_two_pow, Nat.testBit_two_pow]
  have h1 : ((t : ℕ) = k) ↔ k = t := by rw [Fin.ext_iff, eq_comm]
  have h2 : ((h : ℕ) = k) ↔ k = h := by rw [Fin.ext_iff, eq_comm]
  by_cases hk : k = t
  · subst hk
    have h3 : ¬(h : ℕ) = k := fun h4 => hth (h2.1 h4)
    cases h5 : x.testBit k <;> simp [h3, h5]
  · by_cases hk' : k = h
    · subst hk'
      have h3 : ¬(t : ℕ) = k := fun h4 => hth (h1.1 h4).symm
      cases h5 : x.testBit k <;> simp [h3, h5]
    · simp [h1, h2, hk, hk']

theorem xor_lt {t h : Fin m} {x : ℕ} (hx : x < 2 ^ m) :
    x ^^^ (2 ^ (t : ℕ) ^^^ 2 ^ (h : ℕ)) < 2 ^ m :=
  Nat.xor_lt_two_pow hx (Nat.xor_lt_two_pow (Nat.pow_lt_pow_right (by norm_num) t.2)
    (Nat.pow_lt_pow_right (by norm_num) h.2))

/-- The spins `t` and `h` of the state `x` are equal. -/
def parallel (t h x : ℕ) : Bool := Nat.beq (x / 2 ^ t % 2) (x / 2 ^ h % 2)

theorem parallel_iff (t h : Fin m) (x : ℕ) :
    parallel t h x = true ↔ state m x t = state m x h := by
  unfold parallel state
  rw [Nat.beq_eq, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ (t : ℕ)) with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ (h : ℕ)) with h2 | h2 <;> simp [h1, h2]

end Bits

section Bonds

variable {m : ℕ}

theorem flipTwo_ne {t h : Fin m} (s : Config (Fin m)) : flipTwo t h s ≠ s := fun h1 => by
  have h2 := congrFun h1 t
  unfold flipTwo at h2
  rw [ite_eq_left (Or.inl rfl)] at h2
  generalize s t = a at h2
  revert h2
  fin_cases a <;> decide

/-- A product of two one-site operators only joins states that agree on the other sites. -/
theorem two_sites_apply {t h : Fin m} (hth : t ≠ h) (a b : Matrix (Fin 2) (Fin 2) ℂ)
    (s s' : Config (Fin m)) (P : Prop) [Decidable P]
    (hP : P ↔ ∀ k, k ≠ t → k ≠ h → s k = s' k) :
    (onSite t a * onSite h b) s s' = if P then a (s t) (s' t) * b (s h) (s' h) else 0 := by
  rw [onSite_mul_onSite hth]
  by_cases h1 : P
  · rw [ite_eq_left h1, ite_eq_left (hP.1 h1)]
  · rw [ite_eq_right h1, ite_eq_right fun h2 => h1 (hP.2 h2)]

/-- The matrix elements of a bond with a diagonal coupling tensor. -/
theorem bond_xyz_apply {t h : Fin m} (hth : t ≠ h) (x y z : ℚ) (s s' : Config (Fin m)) :
    bond t h (xyzCoupling x y z) s s' = if s' = s then (if s t = s h then (z : ℂ) else -z) / 4
      else if s' = flipTwo t h s then (if s t = s h then (x : ℂ) - y else x + y) / 4 else 0 := by
  have h0 : bond t h (xyzCoupling x y z) s s'
      = ((x : ℂ) * (onSite t (pauli 0) * onSite h (pauli 0)) s s'
        + y * (onSite t (pauli 1) * onSite h (pauli 1)) s s'
        + z * (onSite t (pauli 2) * onSite h (pauli 2)) s s') / 4 := by
    unfold bond xyzCoupling spin
    simp only [Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_mul,
      Matrix.mul_smul, smul_eq_mul, diagonal_apply]
    simp
    ring
  by_cases hP : ∀ k, k ≠ t → k ≠ h → s k = s' k
  · have e1 : s' = s ↔ s' t = s t ∧ s' h = s h := by
      constructor
      · rintro rfl
        exact ⟨rfl, rfl⟩
      · rintro ⟨h1, h2⟩
        funext k
        by_cases hk : k = t
        · rw [hk, h1]
        · by_cases hk' : k = h
          · rw [hk', h2]
          · exact (hP k hk hk').symm
    have e2 : s' = flipTwo t h s ↔ s' t = s t + 1 ∧ s' h = s h + 1 := by
      constructor
      · rintro rfl
        unfold flipTwo
        simp
      · rintro ⟨h1, h2⟩
        funext k
        unfold flipTwo
        by_cases hk : k = t
        · rw [ite_eq_left (Or.inl hk), hk, h1]
        · by_cases hk' : k = h
          · rw [ite_eq_left (Or.inr hk'), hk', h2]
          · rw [ite_eq_right (by tauto)]
            exact (hP k hk hk').symm
    rw [h0, two_sites_apply hth _ _ s s' True (by simpa using hP),
      two_sites_apply hth _ _ s s' True (by simpa using hP),
      two_sites_apply hth _ _ s s' True (by simpa using hP)]
    simp only [e1, e2, ite_true]
    generalize s t = a
    generalize s h = b
    generalize s' t = c
    generalize s' h = d
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp [pauli] <;> ring
  · have e1 : ¬s' = s := by
      rintro rfl
      exact hP fun _ _ _ => rfl
    have e2 : ¬s' = flipTwo t h s := by
      rintro rfl
      refine hP fun k hk hk' => ?_
      unfold flipTwo
      rw [ite_eq_right (by tauto)]
    rw [h0, two_sites_apply hth _ _ s s' False (by simpa using hP),
      two_sites_apply hth _ _ s s' False (by simpa using hP),
      two_sites_apply hth _ _ s s' False (by simpa using hP)]
    simp [e1, e2]

/-- The matrix elements of a bond with a Dzyaloshinskii--Moriya vector in the direction `z`. -/
theorem bond_dm_apply {t h : Fin m} (hth : t ≠ h) (D : ℚ) (s s' : Config (Fin m)) :
    bond t h (dmCoupling D) s s' = if s' = s then (if s t = s h then (1 : ℂ) else -1) / 4
      else if s' = flipTwo t h s then (if s t = s h then (0 : ℂ) else
        (if s t = 0 then 1 - D * Complex.I else 1 + D * Complex.I) / 2) else 0 := by
  have h0 : bond t h (dmCoupling D) s s'
      = ((onSite t (pauli 0) * onSite h (pauli 0)) s s'
        - D * (onSite t (pauli 0) * onSite h (pauli 1)) s s'
        + D * (onSite t (pauli 1) * onSite h (pauli 0)) s s'
        + (onSite t (pauli 1) * onSite h (pauli 1)) s s'
        + (onSite t (pauli 2) * onSite h (pauli 2)) s s') / 4 := by
    unfold bond dmCoupling spin
    simp only [Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_mul,
      Matrix.mul_smul, smul_eq_mul]
    simp
    ring
  by_cases hP : ∀ k, k ≠ t → k ≠ h → s k = s' k
  · have e1 : s' = s ↔ s' t = s t ∧ s' h = s h := by
      constructor
      · rintro rfl
        exact ⟨rfl, rfl⟩
      · rintro ⟨h1, h2⟩
        funext k
        by_cases hk : k = t
        · rw [hk, h1]
        · by_cases hk' : k = h
          · rw [hk', h2]
          · exact (hP k hk hk').symm
    have e2 : s' = flipTwo t h s ↔ s' t = s t + 1 ∧ s' h = s h + 1 := by
      constructor
      · rintro rfl
        unfold flipTwo
        simp
      · rintro ⟨h1, h2⟩
        funext k
        unfold flipTwo
        by_cases hk : k = t
        · rw [ite_eq_left (Or.inl hk), hk, h1]
        · by_cases hk' : k = h
          · rw [ite_eq_left (Or.inr hk'), hk', h2]
          · rw [ite_eq_right (by tauto)]
            exact (hP k hk hk').symm
    rw [h0, two_sites_apply hth _ _ s s' True (by simpa using hP),
      two_sites_apply hth _ _ s s' True (by simpa using hP),
      two_sites_apply hth _ _ s s' True (by simpa using hP),
      two_sites_apply hth _ _ s s' True (by simpa using hP),
      two_sites_apply hth _ _ s s' True (by simpa using hP)]
    simp only [e1, e2, ite_true]
    generalize s t = a
    generalize s h = b
    generalize s' t = c
    generalize s' h = d
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp [pauli] <;>
      ring_nf <;> simp <;> ring
  · have e1 : ¬s' = s := by
      rintro rfl
      exact hP fun _ _ _ => rfl
    have e2 : ¬s' = flipTwo t h s := by
      rintro rfl
      refine hP fun k hk hk' => ?_
      unfold flipTwo
      rw [ite_eq_right (by tauto)]
    rw [h0, two_sites_apply hth _ _ s s' False (by simpa using hP),
      two_sites_apply hth _ _ s s' False (by simpa using hP),
      two_sites_apply hth _ _ s s' False (by simpa using hP),
      two_sites_apply hth _ _ s s' False (by simpa using hP),
      two_sites_apply hth _ _ s s' False (by simpa using hP)]
    simp [e1, e2]

end Bonds

section Rows

/-- An edge with integer matrix elements: the ends `t` and `h`, the amplitudes `a` and `b` for the
reversal of two parallel and two antiparallel spins, and the diagonal value `z`. -/
structure IntEdge where
  /-- The first end. -/
  t : ℕ
  /-- The second end. -/
  h : ℕ
  /-- The amplitude for parallel spins. -/
  a : ℕ
  /-- The amplitude for antiparallel spins. -/
  b : ℕ
  /-- The diagonal value. -/
  z : ℕ

/-- The entries of the edges in the row that belongs to the basis state `x`. The function `rk` gives
the number of a basis state, and `i` is the number of `x`. -/
def edgeRow (rk : ℕ → ℕ) (i x : ℕ) : List IntEdge → List (ℕ × ℕ × ℕ)
  | [] => []
  | e :: l => bif parallel e.t e.h x
      then (i, e.z, 0) :: (rk (x ^^^ (2 ^ e.t ^^^ 2 ^ e.h)), e.a, 0) :: edgeRow rk i x l
      else (i, 0, e.z) :: (rk (x ^^^ (2 ^ e.t ^^^ 2 ^ e.h)), e.b, 0) :: edgeRow rk i x l

/-- The sparse row of the matrix `40000 (H - E)` with `e₀ = -40000 E`. -/
def spinRow (st rk : ℕ → ℕ) (E : List IntEdge) (e₀ i : ℕ) : List (ℕ × ℕ × ℕ) :=
  (i, e₀, 0) :: edgeRow rk i (st i) E

/-- The value of an edge in the row `x` and the column `y`. -/
def edgeValue (e : IntEdge) (x y : ℕ) : ℤ :=
  if y = x then (if parallel e.t e.h x then (e.z : ℤ) else -e.z)
    else if y = x ^^^ (2 ^ e.t ^^^ 2 ^ e.h) then (if parallel e.t e.h x then (e.a : ℤ) else e.b)
      else 0

theorem xor_mask_ne {t h : ℕ} (hth : t ≠ h) (x : ℕ) : x ^^^ (2 ^ t ^^^ 2 ^ h) ≠ x := by
  intro h1
  have h2 := congrArg (fun y => y.testBit t) h1
  simp only [Nat.testBit_xor, Nat.testBit_two_pow] at h2
  have h3 : ¬h = t := fun h4 => hth h4.symm
  cases h4 : x.testBit t <;> simp [h4, h3] at h2

/-- The sparse rows have the values of the edges, if `rk` finds the number of every state that is
reached with a nonzero amplitude. -/
theorem valueAt_edgeRow {st rk : ℕ → ℕ} {i k : ℕ} (E : List IntEdge)
    (hne : ∀ e ∈ E, e.t ≠ e.h) (hik : st k = st i ↔ k = i)
    (hrk : ∀ e ∈ E, (if parallel e.t e.h (st i) then e.a else e.b) ≠ 0 →
      (rk (st i ^^^ (2 ^ e.t ^^^ 2 ^ e.h)) = k ↔ st k = st i ^^^ (2 ^ e.t ^^^ 2 ^ e.h))) :
    valueAt (edgeRow rk i (st i) E) k = (E.map fun e => edgeValue e (st i) (st k)).sum := by
  induction E with
  | nil => rfl
  | cons e l ih =>
    have h1 := ih (fun e he => hne e (List.mem_cons_of_mem _ he))
      fun e he => hrk e (List.mem_cons_of_mem _ he)
    have h2 := hne e (by simp)
    have h3 := hrk e (by simp)
    have h4 := xor_mask_ne h2 (st i)
    rw [List.map_cons, List.sum_cons, ← h1]
    have h0 : edgeRow rk i (st i) (e :: l) = bif parallel e.t e.h (st i)
      then (i, e.z, 0) :: (rk (st i ^^^ (2 ^ e.t ^^^ 2 ^ e.h)), e.a, 0) :: edgeRow rk i (st i) l
      else (i, 0, e.z) :: (rk (st i ^^^ (2 ^ e.t ^^^ 2 ^ e.h)), e.b, 0) :: edgeRow rk i (st i) l :=
      rfl
    rw [h0]
    unfold edgeValue
    have h5 : (i = k) ↔ st k = st i := by rw [hik, eq_comm]
    cases hp : parallel e.t e.h (st i)
    · simp only [hp, cond_false, valueAt, List.map_cons, List.sum_cons, h5, Bool.false_eq_true,
        ite_false] at h3 ⊢
      rw [← add_assoc]
      congr 1
      by_cases h6 : st k = st i
      · rw [ite_eq_left h6, ite_eq_left h6]
        by_cases h7 : e.b = 0
        · simp [h7]
        · rw [ite_eq_right fun h8 => h4 (((h3 h7).1 h8).symm.trans h6)]
          simp
      · rw [ite_eq_right h6, ite_eq_right h6]
        by_cases h7 : e.b = 0
        · simp [h7]
        · simp [h3 h7]
    · simp only [hp, cond_true, valueAt, List.map_cons, List.sum_cons, h5, ite_true] at h3 ⊢
      rw [← add_assoc]
      congr 1
      by_cases h6 : st k = st i
      · rw [ite_eq_left h6, ite_eq_left h6]
        by_cases h7 : e.a = 0
        · simp [h7]
        · rw [ite_eq_right fun h8 => h4 (((h3 h7).1 h8).symm.trans h6)]
          simp
      · rw [ite_eq_right h6, ite_eq_right h6]
        by_cases h7 : e.a = 0
        · simp [h7]
        · simp [h3 h7]

end Rows

end SignFloor.Certificate
