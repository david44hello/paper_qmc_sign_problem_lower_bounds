/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SignFloor.Fock.Defs
public import SignFloor.Domination
public import Mathlib

/-!
# Exponentials of quadratic fermion operators

The exponential of a quadratic operator acts on the creation operators through the exponential of
the one-particle matrix. The trace of a product of such exponentials is a determinant.
-/

@[expose] public section

open Matrix NormedSpace
open scoped Nat Kronecker Polynomial

namespace SignFloor

section Intertwining

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

theorem pow_mul_intertwine {X : Matrix m m ℂ} {Y : Matrix n n ℂ} {C : Matrix m n ℂ}
    (h : X * C = C * Y) (k : ℕ) : X ^ k * C = C * Y ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih, Matrix.mul_assoc,
      ← pow_succ]

/-- If `C` intertwines two matrices, then it intertwines their exponentials. -/
theorem exp_mul_intertwine {X : Matrix m m ℂ} {Y : Matrix n n ℂ} {C : Matrix m n ℂ}
    (h : X * C = C * Y) : exp X * C = C * exp Y := by
  ext a b
  have h1 : HasSum (fun k : ℕ => ∑ c, ((k ! : ℂ)⁻¹ * (X ^ k) a c) * C c b)
      (∑ c, exp X a c * C c b) :=
    hasSum_sum fun c _ => (hasSum_exp_apply X a c).mul_right _
  have h2 : HasSum (fun k : ℕ => ∑ c, C a c * ((k ! : ℂ)⁻¹ * (Y ^ k) c b))
      (∑ c, C a c * exp Y c b) :=
    hasSum_sum fun c _ => (hasSum_exp_apply Y c b).mul_left _
  have h3 : (fun k : ℕ => ∑ c, ((k ! : ℂ)⁻¹ * (X ^ k) a c) * C c b)
      = fun k : ℕ => ∑ c, C a c * ((k ! : ℂ)⁻¹ * (Y ^ k) c b) := by
    funext k
    have h4 := congrFun (congrFun (pow_mul_intertwine h k) a) b
    rw [Matrix.mul_apply, Matrix.mul_apply] at h4
    simp only [mul_assoc, mul_left_comm (C a _), ← Finset.mul_sum, h4]
  rw [h3] at h1
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact h1.unique h2

theorem kronecker_one_pow (A : Matrix m m ℂ) (k : ℕ) :
    (A ⊗ₖ (1 : Matrix n n ℂ)) ^ k = (A ^ k) ⊗ₖ (1 : Matrix n n ℂ) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, ← mul_kronecker_mul, one_mul, ← pow_succ]

theorem one_kronecker_pow (A : Matrix n n ℂ) (k : ℕ) :
    ((1 : Matrix m m ℂ) ⊗ₖ A) ^ k = (1 : Matrix m m ℂ) ⊗ₖ (A ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, ← mul_kronecker_mul, one_mul, ← pow_succ]

theorem exp_kronecker_one (A : Matrix m m ℂ) :
    exp (A ⊗ₖ (1 : Matrix n n ℂ)) = exp A ⊗ₖ (1 : Matrix n n ℂ) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  have h1 := hasSum_exp_apply (A ⊗ₖ (1 : Matrix n n ℂ)) (a, b) (c, d)
  simp only [kronecker_one_pow, kronecker_apply, ← mul_assoc] at h1
  rw [kronecker_apply]
  exact h1.unique ((hasSum_exp_apply A a c).mul_right _)

theorem exp_one_kronecker (A : Matrix n n ℂ) :
    exp ((1 : Matrix m m ℂ) ⊗ₖ A) = (1 : Matrix m m ℂ) ⊗ₖ exp A := by
  ext ⟨a, b⟩ ⟨c, d⟩
  have h1 := hasSum_exp_apply ((1 : Matrix m m ℂ) ⊗ₖ A) (a, b) (c, d)
  simp only [one_kronecker_pow, kronecker_apply, mul_left_comm _ ((1 : Matrix m m ℂ) a c)] at h1
  rw [kronecker_apply]
  exact h1.unique ((hasSum_exp_apply A b d).mul_left _)

end Intertwining

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

section Quadratic

/-- The creation operators anticommute. -/
theorem create_anticomm (i j : ι) : create i * create j + create j * create i = 0 := by
  have h := congrArg conjTranspose (annihilate_anticomm j i)
  rw [conjTranspose_add, conjTranspose_mul, conjTranspose_mul, conjTranspose_zero] at h
  exact h

theorem create_mul_annihilate_mul_create (p r q : ι) :
    create p * annihilate r * create q
      = create q * (create p * annihilate r) + if r = q then create p else 0 := by
  have h1 := eq_sub_of_add_eq (annihilate_create r q)
  have h2 := eq_neg_of_add_eq_zero_left (create_anticomm p q)
  rw [Matrix.mul_assoc, h1, Matrix.mul_sub, ← Matrix.mul_assoc, h2, Matrix.neg_mul, sub_neg_eq_add,
    add_comm, Matrix.mul_assoc]
  congr 1
  split_ifs <;> simp

/-- The commutator of a quadratic operator with a creation operator. -/
theorem quadratic_mul_create (A : Matrix ι ι ℂ) (q : ι) :
    quadratic A * create q = create q * quadratic A + ∑ p, A p q • create p := by
  unfold quadratic
  simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    create_mul_annihilate_mul_create, smul_add, Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  simp

theorem quadratic_conjTranspose (A : Matrix ι ι ℂ) : (quadratic A)ᴴ = quadratic Aᴴ := by
  unfold quadratic create
  simp only [conjTranspose_sum, conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose,
    conjTranspose_apply]
  exact Finset.sum_comm

theorem quadratic_neg (A : Matrix ι ι ℂ) : quadratic (-A) = -quadratic A := by
  unfold quadratic
  simp only [Matrix.neg_apply, neg_smul, Finset.sum_neg_distrib]

/-- The row of all creation operators, as one rectangular matrix. -/
def createRow (ι : Type*) [Fintype ι] [LinearOrder ι] :
    Matrix (Config ι) (ι × Config ι) ℂ := fun s x => create x.1 s x.2

theorem quadratic_mul_createRow (A : Matrix ι ι ℂ) :
    quadratic A * createRow ι
      = createRow ι * (A ⊗ₖ (1 : Op ι) + (1 : Matrix ι ι ℂ) ⊗ₖ quadratic A) := by
  ext s ⟨q, t⟩
  have h1 : (quadratic A * createRow ι) s (q, t)
      = (quadratic A * create q) s t := rfl
  rw [h1, quadratic_mul_create, Matrix.mul_add, Matrix.add_apply, Matrix.add_apply, add_comm]
  congr 1
  · simp only [Matrix.mul_apply, Fintype.sum_prod_type, createRow, kronecker_apply,
      Matrix.one_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [mul_comm]
  · simp only [Matrix.mul_apply, Fintype.sum_prod_type, createRow, kronecker_apply,
      Matrix.one_apply]
    rw [Finset.sum_eq_single q (fun p _ hp => by simp [hp]) (by simp)]
    simp

/-- The exponential of a quadratic operator moves past a creation operator through the exponential
of the one-particle matrix. -/
theorem exp_quadratic_create (A : Matrix ι ι ℂ) (q : ι) :
    exp (quadratic A) * create q = ∑ p, (exp A) p q • (create p * exp (quadratic A)) := by
  have hc : Commute (A ⊗ₖ (1 : Op ι)) ((1 : Matrix ι ι ℂ) ⊗ₖ quadratic A) := by
    unfold Commute SemiconjBy
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, mul_one, one_mul, mul_one]
  have h := exp_mul_intertwine (quadratic_mul_createRow A)
  rw [Matrix.exp_add_of_commute _ _ hc, exp_kronecker_one, exp_one_kronecker,
    ← mul_kronecker_mul, one_mul, mul_one] at h
  ext s t
  have h1 := congrFun (congrFun h s) (q, t)
  have h2 : (exp (quadratic A) * createRow ι) s (q, t)
      = (exp (quadratic A) * create q) s t := rfl
  rw [h2] at h1
  rw [h1, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [kronecker_apply]
  exact mul_left_comm _ _ _

theorem annihilate_mulVec_vacuum (i : ι) : annihilate i *ᵥ (vacuum : Config ι → ℂ) = 0 := by
  ext s
  unfold vacuum
  rw [mulVec_single_one, col_apply, Pi.zero_apply]
  unfold annihilate tensor
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp only [lt_irrefl, ite_false, ite_true]
  generalize s i = x
  fin_cases x <;> simp [lower]

theorem quadratic_mulVec_vacuum (A : Matrix ι ι ℂ) :
    quadratic A *ᵥ (vacuum : Config ι → ℂ) = 0 := by
  unfold quadratic
  simp only [sum_mulVec, smul_mulVec, ← mulVec_mulVec, annihilate_mulVec_vacuum, mulVec_zero,
    smul_zero, Finset.sum_const_zero]

/-- The exponential of a quadratic operator fixes the state without particles. -/
theorem exp_quadratic_mulVec_vacuum (A : Matrix ι ι ℂ) :
    exp (quadratic A) *ᵥ (vacuum : Config ι → ℂ) = vacuum := by
  let C : Matrix (Config ι) Unit ℂ := fun s _ => vacuum s
  have h : quadratic A * C = C * (0 : Matrix Unit Unit ℂ) := by
    rw [Matrix.mul_zero]
    ext s x
    exact congrFun (quadratic_mulVec_vacuum A) s
  have h1 := exp_mul_intertwine h
  rw [NormedSpace.exp_zero, Matrix.mul_one] at h1
  ext s
  exact congrFun (congrFun h1 s) ()

end Quadratic

section Diagonal

/-- The quadratic operator of a diagonal matrix is the energy of the occupation. -/
theorem quadratic_diagonal (d : ι → ℂ) :
    quadratic (diagonal d) = diagonal fun s : Config ι => ∑ i, ((s i : ℕ) : ℂ) * d i := by
  have h1 : quadratic (diagonal d) = ∑ i, d i • number i := by
    unfold quadratic number
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single p (fun q _ hq => by rw [diagonal_apply_ne _ hq.symm, zero_smul])
      (by simp), diagonal_apply_eq]
  rw [h1]
  ext s t
  rw [Matrix.sum_apply]
  by_cases h : s = t
  · subst h
    simp [number_eq, mul_comm]
  · simp [number_eq, h]

/-- The exponential of a diagonal quadratic operator. -/
theorem exp_quadratic_diagonal (d : ι → ℂ) :
    exp (quadratic (diagonal d))
      = diagonal fun s : Config ι => Complex.exp (∑ i, ((s i : ℕ) : ℂ) * d i) := by
  rw [quadratic_diagonal, Matrix.exp_diagonal]
  congr 1
  funext s
  rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ]

/-- The number of particles of an occupation. -/
def particles (s : Config ι) : ℕ := ∑ i, (s i : ℕ)

theorem quadratic_one :
    quadratic (1 : Matrix ι ι ℂ) = diagonal fun s : Config ι => ((particles s : ℕ) : ℂ) := by
  rw [← diagonal_one, quadratic_diagonal]
  congr 1
  funext s
  simp [particles]

theorem particles_of_create_ne_zero {p : ι} {s t : Config ι} (h : create p s t ≠ 0) :
    particles s = particles t + 1 := by
  have h1 := congrFun (congrFun (quadratic_mul_create (1 : Matrix ι ι ℂ) p) s) t
  have h2 : ∑ r, (1 : Matrix ι ι ℂ) r p • create r = create p := by
    simp [Matrix.one_apply]
  rw [h2, quadratic_one, Matrix.add_apply, diagonal_mul, mul_diagonal] at h1
  have h3 : create p s t * ((particles s : ℂ) - (particles t + 1)) = 0 := by
    linear_combination h1
  have h4 := sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left h)
  exact_mod_cast h4

/-- The operator that multiplies a state with `N` particles by `x ^ N`. -/
def particleWeight (x : ℂ) : Op ι := diagonal fun s => x ^ particles s

theorem particleWeight_mul_create (x : ℂ) (p : ι) : particleWeight x * create p = x •
    (create p * particleWeight x) := by
  ext s t
  unfold particleWeight
  rw [diagonal_mul, Matrix.smul_apply, mul_diagonal, smul_eq_mul]
  by_cases h : create p s t = 0
  · simp [h]
  · rw [particles_of_create_ne_zero h]
    ring

end Diagonal

section Trace

open Polynomial in
/-- The derivative of a determinant of polynomials. -/
theorem derivative_det {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ[X]) :
    derivative M.det = trace (M.adjugate * M.map derivative) := by
  have h1 : ∀ i, (M.adjugate * M.map derivative) i i
      = (M.updateCol i fun k => derivative (M k i)).det := fun i => by
    rw [← cramer_apply, cramer_eq_adjugate_mulVec]
    rfl
  unfold trace
  simp only [diag_apply, h1, det_apply, derivative_sum, Units.smul_def, derivative_smul,
    derivative_prod_finset]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), updateCol_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by rw [updateCol_ne (Finset.ne_of_mem_erase hj)]

open Polynomial in
/-- Two polynomials with the same logarithmic derivative and constant term `1` agree. -/
theorem eq_of_derivative_mul_eq {f g : ℂ[X]} (h : derivative f * g = f * derivative g)
    (hf : f.coeff 0 = 1) (hg : g.coeff 0 = 1) : f = g := by
  have h1 : derivative (f - g) * g = (f - g) * derivative g := by
    rw [derivative_sub]
    linear_combination h
  have h2 : ∀ k : ℕ, X ^ (k + 1) ∣ f - g := by
    intro k
    induction k with
    | zero => rw [zero_add, pow_one, X_dvd_iff, coeff_sub, hf, hg, sub_self]
    | succ k ih =>
      obtain ⟨r, hr⟩ := ih
      rw [hr, derivative_mul, derivative_X_pow] at h1
      have h3 : X ^ k * (C ((k + 1 : ℕ) : ℂ) * r * g)
          = X ^ k * (X * (r * derivative g - derivative r * g)) := by
        simp only [Nat.add_sub_cancel] at h1
        linear_combination h1
      have h4 := mul_left_cancel₀ (pow_ne_zero k X_ne_zero) h3
      have h5 := congrArg (fun q : ℂ[X] => q.coeff 0) h4
      simp only [mul_coeff_zero, coeff_C_zero, coeff_X_zero, zero_mul, hg, mul_one] at h5
      have h6 : r.coeff 0 = 0 :=
        (mul_eq_zero.1 h5).resolve_left (Nat.cast_ne_zero.2 k.succ_ne_zero)
      obtain ⟨q, hq⟩ := X_dvd_iff.2 h6
      exact ⟨q, by rw [hr, hq, pow_succ X (k + 1), mul_assoc]⟩
  by_contra h3
  have h4 := natDegree_le_of_dvd (h2 (f - g).natDegree) (sub_ne_zero.2 h3)
  rw [natDegree_X_pow] at h4
  omega

/-- The operator `G` acts on the creation operators through the one-particle matrix `B` and fixes
the state without particles. -/
structure Implements (B : Matrix ι ι ℂ) (G : Op ι) : Prop where
  mul_create : ∀ p, G * create p = ∑ q, B q p • (create q * G)
  mulVec_vacuum : G *ᵥ (vacuum : Config ι → ℂ) = vacuum

theorem implements_exp (A : Matrix ι ι ℂ) : Implements (exp A) (exp (quadratic A)) :=
  ⟨exp_quadratic_create A, exp_quadratic_mulVec_vacuum A⟩

theorem implements_one : Implements (1 : Matrix ι ι ℂ) (1 : Op ι) := by
  refine ⟨fun p => ?_, one_mulVec _⟩
  simp [Matrix.one_apply]

theorem Implements.mul {B B' : Matrix ι ι ℂ} {G G' : Op ι} (h : Implements B G)
    (h' : Implements B' G') : Implements (B * B') (G * G') := by
  refine ⟨fun p => ?_, by rw [← mulVec_mulVec, h'.mulVec_vacuum, h.mulVec_vacuum]⟩
  rw [Matrix.mul_assoc, h'.mul_create, Matrix.mul_sum]
  simp only [Matrix.mul_smul, ← Matrix.mul_assoc, h.mul_create, Matrix.sum_mul, Matrix.smul_mul,
    Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => by rw [mul_comm]

theorem implements_prod (As : List (Matrix ι ι ℂ)) :
    Implements (As.map fun A => exp A).prod (As.map fun A => exp (quadratic A)).prod := by
  induction As with
  | nil => simpa using implements_one
  | cons A As ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons]
    exact (implements_exp A).mul ih

/-- The two-point function of `G` times `1 + B` is the trace of `G` times `B`. -/
theorem trace_create_annihilate_mul {B : Matrix ι ι ℂ} {G : Op ι}
    (h : ∀ p, G * create p = ∑ q, B q p • (create q * G)) :
    (Matrix.of fun r p => trace (G * (create p * annihilate r))) * (1 + B) = trace G • B := by
  have h1 : ∀ r q, trace (create q * G * annihilate r)
      = (if r = q then trace G else 0) - trace (G * (create q * annihilate r)) := by
    intro r q
    rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc,
      eq_sub_of_add_eq (annihilate_create r q), Matrix.mul_sub, trace_sub]
    congr 1
    split_ifs <;> simp
  ext r p
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply,
    of_apply, ← Matrix.mul_assoc, h, Matrix.sum_mul, trace_sum]
  simp only [Matrix.smul_mul, trace_smul, h1, of_apply, smul_eq_mul, mul_sub,
    Finset.sum_sub_distrib]
  simp [mul_comm]

/-- The particle number in the state `G`, multiplied by the determinant of `1 + B`. -/
theorem trace_mul_quadratic_one {B : Matrix ι ι ℂ} {G : Op ι}
    (h : ∀ p, G * create p = ∑ q, B q p • (create q * G)) :
    trace (G * quadratic 1) * det (1 + B) = trace G * trace (adjugate (1 + B) * B) := by
  have h1 : trace (G * quadratic 1)
      = trace (Matrix.of fun r p => trace (G * (create p * annihilate r))) := by
    have h2 : quadratic (1 : Matrix ι ι ℂ) = ∑ p, create p * annihilate p := by
      unfold quadratic
      simp [Matrix.one_apply]
    rw [h2, Matrix.mul_sum, trace_sum]
    rfl
  have h3 := congrArg (fun M => trace (M * adjugate (1 + B))) (trace_create_annihilate_mul h)
  simp only [Matrix.mul_assoc, mul_adjugate, Matrix.mul_smul, Matrix.mul_one, trace_smul,
    Matrix.smul_mul, smul_eq_mul] at h3
  rw [h1, trace_mul_comm (adjugate _), ← h3, mul_comm]

open Polynomial in
/-- If `G` acts on the creation operators through `B`, then its trace is `det (1 + B)`. -/
theorem Implements.trace_eq {B : Matrix ι ι ℂ} {G : Op ι} (h : Implements B G) :
    trace G = det (1 + B) := by
  let f : ℂ[X] := ∑ s, C (G s s) * X ^ particles s
  let M : Matrix ι ι ℂ[X] := 1 + (X : ℂ[X]) • B.map C
  have hf : ∀ x, f.eval x = trace (G * particleWeight x) := fun x => by
    simp [f, trace, particleWeight, eval_finsetSum]
  have hf' : ∀ x, (X * derivative f).eval x = trace (G * particleWeight x * quadratic 1) := fun
      x => by
    rw [quadratic_one]
    simp only [f, trace, particleWeight, eval_mul, eval_X, derivative_sum, eval_finsetSum,
        diag_apply,
      mul_diagonal, Finset.mul_sum, derivative_C_mul_X_pow, eval_C, eval_pow]
    refine Finset.sum_congr rfl fun s _ => ?_
    rcases Nat.eq_zero_or_pos (particles s) with h0 | h0
    · simp [h0]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
      rw [hk, Nat.succ_sub_one, pow_succ]
      ring
  have hM : ∀ x, M.map (eval x) = 1 + x • B := fun x => by
    ext i j
    by_cases hij : i = j <;> simp [M, hij] <;> exact mul_comm _ _
  have hg : ∀ x, M.det.eval x = det (1 + x • B) := fun x => by
    rw [← hM x]
    exact (evalRingHom x).map_det M
  have hM' : M.map derivative = B.map C := by
    ext1 i j
    by_cases hij : i = j <;> simp [M, hij]
  have hg' : ∀ x, (derivative M.det).eval x = trace (adjugate (1 + x • B) * B) := fun x => by
    have h1 : (M.adjugate).map (eval x) = adjugate (1 + x • B) := by
      rw [← hM x]
      exact (evalRingHom x).map_adjugate M
    rw [derivative_det, hM', ← h1]
    simp [trace, Matrix.mul_apply, eval_finsetSum]
  have hx : ∀ x p, G * particleWeight x * create p
      = ∑ q, (x • B) q p • (create q * (G * particleWeight x)) := fun x p => by
    rw [Matrix.mul_assoc, particleWeight_mul_create, Matrix.mul_smul, ← Matrix.mul_assoc,
        h.mul_create,
      Matrix.sum_mul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun q _ => by
      rw [Matrix.smul_mul, smul_smul, Matrix.smul_apply, smul_eq_mul, Matrix.mul_assoc]
  have h1 : X * (derivative f * M.det) = X * (f * derivative M.det) := by
    refine Polynomial.funext fun x => ?_
    have h2 := trace_mul_quadratic_one (hx x)
    rw [Matrix.mul_smul, trace_smul, smul_eq_mul] at h2
    rw [← mul_assoc, eval_mul, hf', hg, h2, eval_mul, eval_mul, hf, hg', eval_X]
    ring
  have hf0 : f.coeff 0 = 1 := by
    have h2 : G (fun _ => 0) (fun _ => 0) = 1 := by
      have h3 := congrFun h.mulVec_vacuum fun _ => 0
      unfold vacuum at h3
      rwa [mulVec_single_one, col_apply, Pi.single_eq_same] at h3
    have h4 : ∀ s : Config ι, s ≠ (fun _ => 0) → particles s ≠ 0 := by
      intro s hs h5
      refine hs (funext fun i => Fin.ext ?_)
      exact (Finset.sum_eq_zero_iff.1 h5) i (Finset.mem_univ i)
    have h5 : particles (fun _ : ι => (0 : Fin 2)) = 0 := by simp [particles]
    simp only [f, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    rw [Finset.sum_eq_single (fun _ => 0)
      (fun s _ hs => by rw [ite_eq_right (h4 s hs).symm, mul_zero]) (by simp), h5, h2]
    simp
  have hg0 : M.det.coeff 0 = 1 := by
    rw [coeff_zero_eq_eval_zero, hg, zero_smul, add_zero, det_one]
  have h3 := eq_of_derivative_mul_eq (mul_left_cancel₀ X_ne_zero h1) hf0 hg0
  have h4 := hf 1
  have h5 : particleWeight (ι := ι) 1 = 1 := by
    unfold particleWeight
    simp
  rw [h3, hg, one_smul, h5, Matrix.mul_one] at h4
  exact h4.symm

/-- The trace of a product of exponentials of quadratic operators is a determinant of one-particle
matrices. -/
theorem trace_prod_exp_quadratic (As : List (Matrix ι ι ℂ)) :
    trace ((As.map fun A => exp (quadratic A)).prod) = det (1 + (As.map fun A => exp A).prod) :=
  (implements_prod As).trace_eq

end Trace

section Unitary

open scoped Matrix.Norms.L2Operator in
/-- Every unitary matrix is the exponential of a skew-Hermitian matrix. -/
theorem exists_skew_exp {n : Type*} [Fintype n] [DecidableEq n] {u : Matrix n n ℂ}
    (hu : u ∈ unitaryGroup n ℂ) : ∃ X : Matrix n n ℂ, Xᴴ = -X ∧ exp X = u := by
  have hn : IsStarNormal u :=
    ⟨(Unitary.star_mul_self_of_mem hu).trans (Unitary.mul_star_self_of_mem hu).symm⟩
  have hs : ∀ z ∈ spectrum ℂ u, ‖z‖ = 1 := fun z hz => by
    simpa using spectrum.subset_circle_of_unitary (𝕜 := ℂ) hu hz
  have hc : ∀ f : ℂ → ℂ, ContinuousOn f (spectrum ℂ u) := fun f =>
    (Matrix.finite_spectrum u).continuousOn f
  refine ⟨cfc Complex.log u, ?_, ?_⟩
  · change star (cfc Complex.log u) = _
    rw [← cfc_star, ← cfc_neg]
    refine cfc_congr fun z hz => ?_
    apply Complex.ext <;> simp [Complex.log_re, hs z hz]
  · rw [← CFC.complex_exp_eq_normedSpace_exp (cfc_predicate _ u),
      ← cfc_comp Complex.exp Complex.log u hn Complex.continuous_exp.continuousOn (hc _)]
    conv_rhs => rw [← cfc_id ℂ u]
    refine cfc_congr fun z hz => ?_
    have hz0 : z ≠ 0 := fun h => by simpa [h] using hs z hz
    exact Complex.exp_log hz0

/-- Every unitary one-particle matrix is implemented on the Fock space by a unitary operator, the
exponential of a skew-Hermitian quadratic operator. -/
theorem exists_second_quantization {u : Matrix ι ι ℂ} (hu : u ∈ unitaryGroup ι ℂ) :
    ∃ G ∈ unitaryGroup (Config ι) ℂ, (∀ i, Gᴴ * annihilate i * G = ∑ p, u i p • annihilate p) ∧
      ∃ X : Matrix ι ι ℂ, Xᴴ = -X ∧ exp X = u ∧ G = exp (quadratic X) := by
  obtain ⟨X, hX, hXu⟩ := exists_skew_exp hu
  have h1 : (exp (quadratic X))ᴴ = exp (-quadratic X) := by
    rw [← Matrix.exp_conjTranspose, quadratic_conjTranspose, hX, quadratic_neg]
  have h2 : exp (quadratic X) * (exp (quadratic X))ᴴ = 1 := by
    rw [h1, ← Matrix.exp_add_of_commute _ _ (Commute.refl (quadratic X)).neg_right, add_neg_cancel,
      NormedSpace.exp_zero]
  have hG : exp (quadratic X) ∈ unitaryGroup (Config ι) ℂ := mem_unitaryGroup_iff.2 h2
  have h3 : (exp (quadratic X))ᴴ * exp (quadratic X) = 1 := mem_unitaryGroup_iff'.1 hG
  refine ⟨exp (quadratic X), hG, fun i => ?_, X, hX, hXu, rfl⟩
  have h4 : ∀ q, annihilate q * (exp (quadratic X))ᴴ
      = ∑ p, star (u p q) • ((exp (quadratic X))ᴴ * annihilate p) := fun q => by
    have h5 := congrArg conjTranspose (exp_quadratic_create X q)
    rw [hXu, conjTranspose_mul, conjTranspose_sum] at h5
    simp only [conjTranspose_smul, conjTranspose_mul, create, conjTranspose_conjTranspose] at h5
    exact h5
  have h6 : ∀ q, annihilate q
      = ∑ p, star (u p q) • ((exp (quadratic X))ᴴ * annihilate p * exp (quadratic X)) := fun q => by
    have h7 := congrArg (· * exp (quadratic X)) (h4 q)
    simpa only [Matrix.mul_assoc, h3, Matrix.mul_one, Matrix.sum_mul, Matrix.smul_mul] using h7
  have h8 : ∀ p, ∑ q, u i q * star (u p q) = if i = p then 1 else 0 := fun p => by
    have h9 := congrFun (congrFun (mem_unitaryGroup_iff.1 hu) i) p
    rwa [Matrix.mul_apply, Matrix.one_apply] at h9
  calc (exp (quadratic X))ᴴ * annihilate i * exp (quadratic X)
      = ∑ p, (∑ q, u i q * star (u p q)) •
          ((exp (quadratic X))ᴴ * annihilate p * exp (quadratic X)) := by
        simp only [h8, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
          ite_true]
    _ = ∑ q, u i q • annihilate q := by
        simp only [Finset.sum_smul, mul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [← Finset.smul_sum, ← h6 q]

end Unitary

end SignFloor
