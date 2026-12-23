/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib

/-!
# Definitions

All definitions that the main theorems use, from spin models to the lattices of Table 1.

Outside the range for which a definition is meant, Lean still gives a value. A quotient by zero, the
logarithm of zero and the least eigenvalue of a matrix without rows are `0`, and `√x = 0` for
`x < 0`. So free energies and costs have their meaning for Hermitian matrices with at least one row,
`N ≥ 1`, `β > 0` and unitary rotations, and the auxiliary fields for `L ≥ 1` and `U ≥ 0`.
-/

@[expose] public section

open Matrix
open scoped Kronecker

namespace SignFloor

noncomputable section

/-! ## Spin models and comparison matrices -/

section Spins

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A computational basis state of a system of spins 1/2: one bit for each site. -/
abbrev Config (V : Type*) := V → Fin 2
/-- An operator on `(ℂ²)^{⊗V}`, written as a matrix in the computational basis. -/
abbrev Op (V : Type*) := Matrix (Config V) (Config V) ℂ
/-- The tensor product of one `2 × 2` matrix for each site. -/
def tensor (a : V → Matrix (Fin 2) (Fin 2) ℂ) : Op V := fun s t => ∏ i, a i (s i) (t i)
/-- The Pauli matrices `σˣ`, `σʸ`, `σᶻ`. -/
def pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]
/-- The matrix `a` acting on site `i`, and the identity on every other site. -/
def onSite (i : V) (a : Matrix (Fin 2) (Fin 2) ℂ) : Op V := tensor (Pi.mulSingle i a)
/-- The spin operator `S_i^μ = σ_i^μ / 2`. -/
def spin (i : V) (μ : Fin 3) : Op V := (1 / 2 : ℂ) • onSite i (pauli μ)
/-- The bond term `S_iᵀ J S_j`. -/
def bond (i j : V) (J : Matrix (Fin 3) (Fin 3) ℝ) : Op V :=
  ∑ μ, ∑ ν, (J μ ν : ℂ) • (spin i μ * spin j ν)
/-- The Zeeman term `∑ i, B_i · S_i`. -/
def zeeman (B : V → Fin 3 → ℝ) : Op V := ∑ i, ∑ μ, (B i μ : ℂ) • spin i μ

/-- A bilinear spin model on a finite simple graph. Every edge is written once, as an ordered
pair `(i, j)`, and carries one real `3 × 3` coupling tensor `J`. Every site carries a field `B`.
There are no self-loops, and no unordered pair occurs twice. -/
structure SpinModel (V : Type*) where
  edges : Finset (V × V)
  J : V × V → Matrix (Fin 3) (Fin 3) ℝ
  B : V → Fin 3 → ℝ
  loopless : ∀ e ∈ edges, e.1 ≠ e.2
  simple : ∀ e ∈ edges, (e.2, e.1) ∉ edges

/-- The Hamiltonian `∑ₑ S_iᵀ Jₑ S_j + ∑ᵢ B_i · S_i`. -/
def SpinModel.hamiltonian (M : SpinModel V) : Op V :=
  ∑ e ∈ M.edges, bond e.1 e.2 (M.J e) + zeeman M.B
/-- The matrix `U† H U`. -/
def rotated {n : Type*} [Fintype n] (U H : Matrix n n ℂ) : Matrix n n ℂ := Uᴴ * H * U
/-- The single-site rotation `⨂ᵢ uᵢ` with `uᵢ ∈ SU(2)`. -/
def siteRotation (u : V → specialUnitaryGroup (Fin 2) ℂ) : Op V := tensor fun i => (u i).1
/-- The comparison matrix: every off-diagonal entry is replaced by its negative modulus. -/
def comparison {n : Type*} [DecidableEq n] (H : Matrix n n ℂ) : Matrix n n ℂ :=
  fun a b => if a = b then H a a else -(‖H a b‖ : ℂ)
/-- The least eigenvalue of a Hermitian matrix. -/
def minEigenvalue {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ) : ℝ :=
  sInf (spectrum ℝ H)
/-- The `k`-th singular value of a real matrix, in decreasing order and counted from zero. -/
def singularValue {m : ℕ} (J : Matrix (Fin m) (Fin m) ℝ) (k : ℕ) : ℝ :=
  (toEuclideanLin J).singularValues k
/-- The least singular value of a real `3 × 3` matrix. -/
def sigmaMin (J : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := singularValue J 2
/-- The upper left `2 × 2` block of a `3 × 3` matrix. -/
def block (M : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  M.submatrix Fin.castSucc Fin.castSucc
/-- The rotation `O` of `ℝ³` induced by a unitary `u`, with `u† σ^μ u = ∑ α, O_{μα} σ^α`. -/
def adjointRotation (u : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun μ α => (1 / 2) * (trace (uᴴ * pauli μ * u * pauli α)).re
/-- The intensive bond sum `N⁻¹ ∑ₑ σ_min(Jₑ)`. -/
def SpinModel.bondSum (M : SpinModel V) : ℝ :=
  (∑ e ∈ M.edges, sigmaMin (M.J e)) / Fintype.card V
/-- The pairs of basis states that differ exactly at the two ends of `e`. -/
def pairSupport (e : V × V) : Set (Config V × Config V) :=
  {p | ∀ k, p.1 k ≠ p.2 k ↔ k = e.1 ∨ k = e.2}
/-- The bond term `¼ ∑ J_{μν} σ^μ ⊗ σ^ν` on two spins. The basis state `(a, b)` is `|ab⟩`. -/
def twoSpin (J : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (1 / 4 : ℂ) • ∑ μ, ∑ ν, (J μ ν : ℂ) • (pauli μ ⊗ₖ pauli ν)
/-- The matrix of `v ↦ D × v`. -/
def crossMatrix (D : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -D 2, D 1; D 2, 0, -D 0; -D 1, D 0, 0]
/-- The entrywise complex conjugate of a matrix. -/
def conjugate {m n : Type*} (A : Matrix m n ℂ) : Matrix m n ℂ := A.map (starRingEnd ℂ)
/-- The free-energy density `-(β N)⁻¹ log Tr e^{-β H}` of a system of `N` sites. -/
def freeEnergy {n : Type*} [Fintype n] [DecidableEq n] (N : ℕ) (β : ℝ) (H : Matrix n n ℂ) : ℝ :=
  -Real.log (trace (NormedSpace.exp (-(β : ℂ) • H))).re / (β * N)
/-- The comparison cost `Δf(β, U)` at inverse temperature `β`. -/
def cost {n : Type*} [Fintype n] [DecidableEq n] (N : ℕ) (β : ℝ) (H U : Matrix n n ℂ) : ℝ :=
  freeEnergy N β H - freeEnergy N β (comparison (rotated U H))
/-- The comparison cost `Δf(∞, U)` of the ground energies at temperature zero. -/
def groundCost {n : Type*} [Fintype n] [DecidableEq n] (N : ℕ) (H U : Matrix n n ℂ) : ℝ :=
  minEigenvalue H / N - minEigenvalue (comparison (rotated U H)) / N
/-- The least cost over all single-site rotations at inverse temperature `β`. -/
def optimalCost (β : ℝ) (H : Op V) : ℝ :=
  ⨅ u : V → specialUnitaryGroup (Fin 2) ℂ, cost (Fintype.card V) β H (siteRotation u)
/-- The least cost over all single-site rotations at temperature zero. -/
def optimalGroundCost (H : Op V) : ℝ :=
  ⨅ u : V → specialUnitaryGroup (Fin 2) ℂ, groundCost (Fintype.card V) H (siteRotation u)

end Spins

/-! ## Families of Hamiltonians and groups of unitaries -/

section Families

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The operator norm of a matrix on `ℂⁿ` with its Euclidean norm. -/
def opNorm (A : Matrix n n ℂ) : ℝ := ‖toEuclideanCLM (n := n) (𝕜 := ℂ) A‖
/-- The Frobenius norm. -/
def frobeniusNorm (A : Matrix n n ℂ) : ℝ := √(∑ a, ∑ b, ‖A a b‖ ^ 2)
/-- The ground energy density of the family `H₀ + g H₁`. -/
def familyEnergy (N : ℕ) (H₀ H₁ : Matrix n n ℂ) (g : ℝ) : ℝ :=
  minEigenvalue (H₀ + (g : ℂ) • H₁) / N
/-- The supremum of the ground energy densities of the comparison matrices over a group. -/
def familyCeiling (G : Subgroup (unitaryGroup n ℂ)) (N : ℕ) (H₀ H₁ : Matrix n n ℂ) (g : ℝ) : ℝ :=
  ⨆ U : G, minEigenvalue (comparison (rotated U.1.1 (H₀ + (g : ℂ) • H₁))) / N
/-- The infimum of the comparison costs at temperature zero over a group of unitaries. -/
def familyCost (G : Subgroup (unitaryGroup n ℂ)) (N : ℕ) (H₀ H₁ : Matrix n n ℂ) (g : ℝ) : ℝ :=
  ⨅ U : G, groundCost N (H₀ + (g : ℂ) • H₁) U.1.1

end Families

/-! ## Two clusters of spins -/

section Clusters

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- The Heisenberg coupling `∑ J_{ab} S_a · S_b` between two clusters `A` and `B`. -/
def clusterCoupling (J : A → B → ℝ) : Matrix (Config A × Config B) (Config A × Config B) ℂ :=
  ∑ a, ∑ b, (J a b : ℂ) • ∑ μ, spin a μ ⊗ₖ spin b μ
/-- The part of an operator on two clusters whose entries change the state of both clusters. -/
def twoClusterFlip {m n : Type*} [DecidableEq m] [DecidableEq n]
    (H : Matrix (m × n) (m × n) ℂ) : Matrix (m × n) (m × n) ℂ :=
  fun p q => if p.1 ≠ q.1 ∧ p.2 ≠ q.2 then H p q else 0
/-- The operator `H_{AB}^{(2)}` for cluster rotations `U_A` and `U_B`. -/
def flipPart (J : A → B → ℝ) (UA : Op A) (UB : Op B) :
    Matrix (Config A × Config B) (Config A × Config B) ℂ :=
  twoClusterFlip (rotated (UA ⊗ₖ UB) (clusterCoupling J))
/-- The squared Frobenius norm. -/
def frobeniusSq {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℂ) : ℝ :=
  ∑ p, ∑ q, ‖X p q‖ ^ 2
/-- The Bloch vector `⟨α| U† σ_a U |α⟩` of site `a` in the rotated basis state `α`. -/
def bloch (U : Op A) (a : A) (α : Config A) : Fin 3 → ℝ :=
  fun μ => (rotated U (onSite a (pauli μ)) α α).re
/-- The `3 × 3` block `G_{a,a'}` of the Bloch--Gram matrix of a cluster. -/
def gram (U : Op A) (a a' : A) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun μ ν => 1 / 2 ^ Fintype.card A * ∑ α, bloch U a α μ * bloch U a' α ν
/-- The rotated Pauli matrix `U† σ_a^μ U`. -/
def rotatedPauli (U : Op A) (a : A) (μ : Fin 3) : Op A := rotated U (onSite a (pauli μ))
/-- The couplings of a single bond of strength `J` between the sites `a` and `b`. -/
def singleBond (a : A) (b : B) (J : ℝ) : A → B → ℝ :=
  fun a' b' => if a' = a ∧ b' = b then J else 0
/-- The witness `W(M) = ∑ M_{μν} σ̃_a^μ ⊗ σ̃_b^ν` for a real `3 × 3` matrix `M`. -/
def pauliWitness (UA : Op A) (UB : Op B) (a : A) (b : B) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Config A × Config B) (Config A × Config B) ℂ :=
  ∑ μ, ∑ ν, (M μ ν : ℂ) • (rotatedPauli UA a μ ⊗ₖ rotatedPauli UB b ν)
/-- The rotated exchange operator `2 S_a · S_b + 1/2`. -/
def swapWitness (UA : Op A) (UB : Op B) (a : A) (b : B) :
    Matrix (Config A × Config B) (Config A × Config B) ℂ :=
  rotated (UA ⊗ₖ UB) ((2 : ℂ) • (∑ μ, spin a μ ⊗ₖ spin b μ) + (1 / 2 : ℂ) • 1)

end Clusters

section TraceNorm

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The trace norm (Schatten norm of order one): the sum of the singular values. -/
def traceNorm (X : Matrix m m ℂ) : ℝ :=
  ∑ i, √((isHermitian_conjTranspose_mul_self X).eigenvalues i)
/-- The sum of the moduli of all entries. -/
def entryNorm (X : Matrix m m ℂ) : ℝ := ∑ p, ∑ q, ‖X p q‖

end TraceNorm

/-! ## Dimers -/

section Dimers

/-- The couplings of the two-bond Shastry--Sutherland fan `J' (S₁ + S₂) · S₃`. -/
def fanTwo (J : ℝ) : Fin 2 → Fin 2 → ℝ := fun _ b => if b = 0 then J else 0
/-- The couplings of the three-bond fan `J (S₁ · S₃ + S₂ · S₃ + S₂ · S₄)`. -/
def fanThree (J : ℝ) : Fin 2 → Fin 2 → ℝ := fun a b => if a = 0 ∧ b = 1 then 0 else J
/-- The position of a two-spin state in the list `|00⟩, |01⟩, |10⟩, |11⟩`. -/
def pairIndex (s : Config (Fin 2)) : Fin 4 := ![![0, 1], ![2, 3]] (s 0) (s 1)
/-- The operator on two spins with a given matrix in the basis `|00⟩, |01⟩, |10⟩, |11⟩`. -/
def pairOp (M : Matrix (Fin 4) (Fin 4) ℂ) : Op (Fin 2) := fun s t => M (pairIndex s) (pairIndex t)
/-- The third root of unity `e^{2πi/3}`. -/
def omega : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
/-- The singlet and the three discrete Fourier combinations
`(|t₊⟩ + ω^k |t₀⟩ + ω^{2k} |t₋⟩) / √3` of the triplets, as the columns of a `4 × 4` matrix. -/
def dftMatrix : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 1 / √3, 1 / √3, 1 / √3;
     1 / √2, 1 / √3 * (1 / √2), 1 / √3 * (omega / √2), 1 / √3 * (omega ^ 2 / √2);
     -(1 / √2), 1 / √3 * (1 / √2), 1 / √3 * (omega / √2), 1 / √3 * (omega ^ 2 / √2);
     0, 1 / √3, 1 / √3 * omega ^ 2, 1 / √3 * (omega ^ 2) ^ 2]
/-- The singlet and Fourier basis `U_DFT` of two spins. -/
def dftBasis : Op (Fin 2) := pairOp dftMatrix
/-- The magnetic singlet-triplet basis: the columns are the singlet `(|01⟩ - |10⟩)/√2`, `|00⟩`,
`(|01⟩ + |10⟩)/√2` and `|11⟩`. -/
def stMatrix : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 1, 0, 0; 1 / √2, 0, 1 / √2, 0; -(1 / √2), 0, 1 / √2, 0; 0, 0, 0, 1]
/-- The singlet-triplet basis of two spins. -/
def stBasis : Op (Fin 2) := pairOp stMatrix

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- The Heisenberg exchange `S_i · S_j`. -/
def exchange (i j : D) : Op D := ∑ μ, spin i μ * spin j μ
/-- The state of the dimer `m` in a state of all sites `D × Fin 2`. -/
def dimerState (s : Config (D × Fin 2)) (m : D) : Config (Fin 2) := fun i => s (m, i)
/-- The tensor product of one two-spin operator for each dimer. -/
def dimerTensor (x : D → Op (Fin 2)) : Op (D × Fin 2) :=
  fun s t => ∏ m, x m (dimerState s m) (dimerState t m)
/-- The singlet `(|01⟩ - |10⟩)/√2`. -/
def singlet : Config (Fin 2) → ℂ := fun s => stBasis s ![0, 0]
/-- The product of the singlets of all dimers. -/
def singletProduct (D : Type*) [Fintype D] : Config (D × Fin 2) → ℂ :=
  fun s => ∏ m, singlet (dimerState s m)
/-- The product `U_ST ⊗ ⋯ ⊗ U_ST` of the singlet-triplet bases of all dimers. -/
def stTotal (D : Type*) [Fintype D] : Op (D × Fin 2) := dimerTensor fun _ => stBasis
/-- The component `S^μ_{m,1} + S^μ_{m,2}` of the total spin of the dimer `m`. -/
def dimerSpin (m : D) (μ : Fin 3) : Op (D × Fin 2) := spin (m, 0) μ + spin (m, 1) μ
/-- The Hamiltonian `J_d ∑_m S_{m,1} · S_{m,2} + ∑_k J'_k (S_{A k,1} + S_{A k,2}) · S_{B k}`. -/
def dimerHamiltonian {K : Type*} [Fintype K] (Jd : ℝ) (J' : K → ℝ) (A : K → D)
    (B : K → D × Fin 2) : Op (D × Fin 2) :=
  (Jd : ℂ) • ∑ m, exchange (m, 0) (m, 1)
    + ∑ k, (J' k : ℂ) • ∑ μ, dimerSpin (A k) μ * spin (B k) μ
/-- The configuration `(s, s, …)` of the coordinates of the singlet product. -/
def zeroConfig (D : Type*) : Config (D × Fin 2) := fun _ => 0

end Dimers

/-! ## Fermions and the Hubbard model -/

section Fermions

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- The `2 × 2` matrix that maps `|1⟩` to `|0⟩`. -/
def lower : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
/-- The annihilation operator of mode `i`: the sign `(-1)^{n_j}` on all modes `j < i`, the lowering
matrix on mode `i`, and the identity on all modes `j > i`. -/
def annihilate (i : ι) : Op ι :=
  tensor fun j => if j < i then pauli 2 else if j = i then lower else 1
/-- The creation operator of mode `i`. -/
def create (i : ι) : Op ι := (annihilate i)ᴴ
/-- The number operator of mode `i`. -/
def number (i : ι) : Op ι := create i * annihilate i

end Fermions

/-- The diagonal block of a matrix that belongs to the basis states with the property `P`. -/
def restrict {n : Type*} (P : n → Prop) (A : Matrix n n ℂ) : Matrix {s // P s} {s // P s} ℂ :=
  A.submatrix Subtype.val Subtype.val

section Hubbard

variable {M : ℕ}

/-- The fermion modes of `M` sites with two spin directions, ordered with spin up first. -/
def Mode (M : ℕ) := Fin M ⊕ₗ Fin M
instance : Fintype (Mode M) := inferInstanceAs (Fintype (Fin M ⊕ₗ Fin M))
instance : LinearOrder (Mode M) := inferInstanceAs (LinearOrder (Fin M ⊕ₗ Fin M))
/-- The mode of a particle with spin up at site `i`. -/
def up (i : Fin M) : Mode M := toLex (Sum.inl i)
/-- The mode of a particle with spin down at site `i`. -/
def down (i : Fin M) : Mode M := toLex (Sum.inr i)
/-- The hopping term `∑ t_{ij} c†_{iσ} c_{jσ}`. -/
def hopping (T : Matrix (Fin M) (Fin M) ℂ) : Op (Mode M) :=
  ∑ i, ∑ j, T i j • (create (up i) * annihilate (up j) + create (down i) * annihilate (down j))
/-- The Hubbard Hamiltonian `∑ t_{ij} c†_{iσ} c_{jσ} + U ∑ n_{i↑} n_{i↓}`. -/
def hubbard (T : Matrix (Fin M) (Fin M) ℂ) (U : ℝ) : Op (Mode M) :=
  hopping T + (U : ℂ) • ∑ i, number (up i) * number (down i)
/-- The interaction tensor `V_{pq;rs} = U ∑ i, u*_{ip} u_{iq} v*_{ir} v_{is}` in the orbitals `u`
for spin up and `v` for spin down. -/
def interactionTensor (U : ℝ) (u v : Matrix (Fin M) (Fin M) ℂ) (p q r s : Fin M) : ℂ :=
  U * ∑ i, star (u i p) * u i q * (star (v i r) * v i s)
/-- The Hubbard Hamiltonian written in the orbitals `c_{i↑} = ∑ u_{ip} c_{p↑}` and
`c_{i↓} = ∑ v_{ip} c_{p↓}`, as a matrix in the occupation basis of the new orbitals. -/
def orbitalHubbard (T : Matrix (Fin M) (Fin M) ℂ) (U : ℝ) (u v : Matrix (Fin M) (Fin M) ℂ) :
    Op (Mode M) :=
  ∑ p, ∑ q, ((uᴴ * T * u) p q • (create (up p) * annihilate (up q))
      + (vᴴ * T * v) p q • (create (down p) * annihilate (down q)))
    + ∑ p, ∑ q, ∑ r, ∑ s, interactionTensor U u v p q r s
      • (create (up p) * annihilate (up q) * (create (down r) * annihilate (down s)))
/-- The mean inverse participation ratio `M⁻¹ ∑ |u_{ip}|⁴`. -/
def participation (u : Matrix (Fin M) (Fin M) ℂ) : ℝ := (∑ i, ∑ p, ‖u i p‖ ^ 4) / M
/-- A site permutation times local phases. -/
def IsMonomial (u : Matrix (Fin M) (Fin M) ℂ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin M)) (θ : Fin M → ℂ), (∀ i, ‖θ i‖ = 1) ∧
    ∀ i p, u i p = if p = σ i then θ i else 0
/-- The weight of the entries of the interaction tensor with `p ≠ q` and `r ≠ s`. -/
def twoFlipWeight (U : ℝ) (u v : Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  ∑ p, ∑ q, ∑ r, ∑ s, if p ≠ q ∧ r ≠ s then ‖interactionTensor U u v p q r s‖ ^ 2 else 0
/-- The weight of all entries of the interaction tensor with `(p, r) ≠ (q, s)`. -/
def offDiagonalWeight (U : ℝ) (u v : Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  ∑ p, ∑ q, ∑ r, ∑ s, if (p, r) ≠ (q, s) then ‖interactionTensor U u v p q r s‖ ^ 2 else 0
/-- The weight `∑ |V_{pp;rr}|²` of the diagonal entries of the interaction tensor. -/
def diagonalWeight (U : ℝ) (u v : Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  ∑ p, ∑ r, ‖interactionTensor U u v p p r r‖ ^ 2
/-- The number of particles with spin up in an occupation. -/
def upCount (s : Config (Mode M)) : ℕ := ∑ i, (s (up i) : ℕ)
/-- The number of particles with spin down in an occupation. -/
def downCount (s : Config (Mode M)) : ℕ := ∑ i, (s (down i) : ℕ)
/-- The occupations with `a` particles with spin up and `b` particles with spin down. -/
def InSector (a b : ℕ) (s : Config (Mode M)) : Prop := upCount s = a ∧ downCount s = b
instance (a b : ℕ) : DecidablePred (InSector (M := M) a b) := fun _ =>
  inferInstanceAs (Decidable (_ ∧ _))
/-- The cost `Δf(β, u, v)` in the sector with `a` particles of spin up and `b` of spin down. -/
def orbitalCost (T : Matrix (Fin M) (Fin M) ℂ) (U : ℝ) (a b : ℕ) (β : ℝ)
    (u v : Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  freeEnergy M β (restrict (InSector a b) (hubbard T U))
    - freeEnergy M β (comparison (restrict (InSector a b) (orbitalHubbard T U u v)))
/-- Hopping `-t` on the four edges of the cycle `0, 1, 2, 3`. -/
def squareHopping (t : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (-(t : ℂ)) • !![0, 1, 0, 1; 1, 0, 1, 0; 0, 1, 0, 1; 1, 0, 1, 0]
/-- The orbitals `A₋, A₊, B₊, B₋` for spin up. -/
def squareUp : Matrix (Fin 4) (Fin 4) ℂ :=
  ((√2)⁻¹ : ℂ) • !![1, 1, 0, 0; 0, 0, 1, 1; -1, 1, 0, 0; 0, 0, 1, -1]
/-- The same orbitals for spin down, with the signs of `A₋` and `B₋` changed. -/
def squareDown : Matrix (Fin 4) (Fin 4) ℂ :=
  ((√2)⁻¹ : ℂ) • !![-1, 1, 0, 0; 0, 0, 1, -1; 1, 1, 0, 0; 0, 0, 1, 1]

end Hubbard

/-! ## Auxiliary fields -/

section Fields

open MeasureTheory ProbabilityTheory Filter

variable {M : ℕ}

/-- The one-body part `∑ t_{ij} c†_{iσ} c_{jσ} - μ ∑ (n_{i↑} + n_{i↓} - 1)`. -/
def hoppingPart (T : Matrix (Fin M) (Fin M) ℝ) (μ : ℝ) : Op (Mode M) :=
  hopping (T.map Complex.ofReal) - (μ : ℂ) • ∑ i, (number (up i) + number (down i) - 1)
/-- The centered interaction `U ∑ (n_{i↑} - 1/2) (n_{i↓} - 1/2)`. -/
def interactionPart (M : ℕ) (U : ℝ) : Op (Mode M) :=
  (U : ℂ) • ∑ i, (number (up i) - (1 / 2 : ℂ) • 1) * (number (down i) - (1 / 2 : ℂ) • 1)
/-- The centered grand-canonical Hubbard Hamiltonian `K(μ, U)`. -/
def centeredHubbard (T : Matrix (Fin M) (Fin M) ℝ) (μ U : ℝ) : Op (Mode M) :=
  hoppingPart T μ + interactionPart M U
/-- The partition function `Z(μ, U) = Tr e^{-β K(μ, U)}`. -/
def partitionFunction (T : Matrix (Fin M) (Fin M) ℝ) (β μ U : ℝ) : ℂ :=
  trace (NormedSpace.exp (-(β : ℂ) • centeredHubbard T μ U))
/-- The partition function `Tr (e^{-Δτ K₀} e^{-Δτ V})^L` with `L` slices of length `Δτ = β / L`. -/
def slicedPartitionFunction (T : Matrix (Fin M) (Fin M) ℝ) (β μ U : ℝ) (L : ℕ) : ℂ :=
  trace ((NormedSpace.exp (-((β / L : ℝ) : ℂ) • hoppingPart T μ)
    * NormedSpace.exp (-((β / L : ℝ) : ℂ) • interactionPart M U)) ^ L)
/-- The one-particle propagator `e^{-Δτ T} e^{Δτ μ + i α diag(x)}` of one slice. -/
def slicePropagator (T : Matrix (Fin M) (Fin M) ℝ) (μ τ α : ℝ) (x : Fin M → ℝ) :
    Matrix (Fin M) (Fin M) ℂ :=
  NormedSpace.exp (-(τ : ℂ) • T.map Complex.ofReal)
    * diagonal fun i => Complex.exp (τ * μ + Complex.I * α * x i)
/-- The one-particle propagator `B[φ] = ∏ e^{-Δτ T} e^{Δτ μ + i α diag(φ_l)}` of all slices. -/
def propagator (T : Matrix (Fin M) (Fin M) ℝ) (μ τ α : ℝ) {L : ℕ} (φ : Fin L → Fin M → ℝ) :
    Matrix (Fin M) (Fin M) ℂ :=
  (List.ofFn fun l => slicePropagator T μ τ α (φ l)).prod
/-- The weight `w_L[φ] = e^{-i α ∑ φ} det (1 + B↑[φ]) det (1 + B↓[φ])`, where `B↑ = B↓`. -/
def fieldWeight (T : Matrix (Fin M) (Fin M) ℝ) (μ τ α : ℝ) {L : ℕ} (φ : Fin L → Fin M → ℝ) : ℂ :=
  Complex.exp (-(Complex.I * α * ∑ l, ∑ i, (φ l i : ℂ)))
    * (det (1 + propagator T μ τ α φ) * det (1 + propagator T μ τ α φ))
/-- The law of independent standard normal fields `φ_{i,l}`, one for each slice and site. -/
def gaussianField (L M : ℕ) : Measure (Fin L → Fin M → ℝ) :=
  Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1
/-- The partition function `e^{β M (U/4 - μ)} ∫ |w_L[φ]|` of the modulus of the weight, with
`Δτ = β / L` and `α = √(Δτ U)`. -/
def modulusPartitionFunction (T : Matrix (Fin M) (Fin M) ℝ) (β μ U : ℝ) (L : ℕ) : ℝ :=
  Real.exp (β * M * (U / 4 - μ))
    * ∫ φ, ‖fieldWeight T μ (β / L) (√(β / L * U)) φ‖ ∂gaussianField L M
/-- The grand-canonical free energy for each site, `-(β M)⁻¹ log Z(μ, U)`. -/
def grandFreeEnergy (T : Matrix (Fin M) (Fin M) ℝ) (β μ U : ℝ) : ℝ :=
  freeEnergy M β (centeredHubbard T μ U)
/-- The sign cost of the charge field: the free energy of `K(μ, U)` minus the free energy of the
limit `L → ∞` of the partition functions of the modulus. -/
def fieldCost (T : Matrix (Fin M) (Fin M) ℝ) (β μ U : ℝ) : ℝ :=
  grandFreeEnergy T β μ U
    - -Real.log (limUnder atTop fun L => modulusPartitionFunction T β μ U L) / (β * M)

end Fields

/-! ## Periodic lattices that are covered by translated clusters -/

/-- A crystal with `ns` sites and `nb` bonds in each cell of `ℤᵈ`, together with `nc` clusters of
`m` sites and `ne` weighted bonds for each cell. The bond `b` starts at the site `src b` of a cell
and ends at the site `dst b` of the cell that is `step b` away. The site `p` of the cluster `c` is
the site `sub c p` of the cell `pos c p`. The bond `e` of the cluster `c` goes from its site
`tail c e` to its site `head c e`, belongs to the bond `kind c e` of the crystal and has the weight
`weight c e`. These are data only, the conditions on them are in `IsCover`. -/
structure Crystal (d ns nb nc m ne : ℕ) where
  src : Fin nb → Fin ns
  dst : Fin nb → Fin ns
  step : Fin nb → Fin d → ℤ
  pos : Fin nc → Fin m → Fin d → ℤ
  sub : Fin nc → Fin m → Fin ns
  tail : Fin nc → Fin ne → Fin m
  head : Fin nc → Fin ne → Fin m
  kind : Fin nc → Fin ne → Fin nb
  weight : Fin nc → Fin ne → ℚ

namespace Crystal

variable {d ns nb nc m ne : ℕ}

/-- The conditions on the data: all steps have coordinates of modulus at most `1`, positions in a
cluster differ by at most `2`, different bonds are different pairs of sites, no bond joins a site to
itself, no bond occurs in both directions, different sites of a cluster are different, every bond of
a cluster is a translate of its bond in the crystal, and the weights of each bond add up to `1`. -/
structure IsCover (K : Crystal d ns nb nc m ne) : Prop where
  step_le : ∀ b i, |K.step b i| ≤ 1
  pos_le : ∀ c p q i, |K.pos c p i - K.pos c q i| ≤ 2
  bond_injective : ∀ b b', K.src b = K.src b' → K.dst b = K.dst b' → K.step b = K.step b' → b = b'
  loopless : ∀ b, K.src b = K.dst b → K.step b ≠ 0
  one_direction : ∀ b b', K.src b = K.dst b' → K.dst b = K.src b' → K.step b + K.step b' ≠ 0
  site_injective : ∀ c p q, K.sub c p = K.sub c q → K.pos c p = K.pos c q → p = q
  tail_sub : ∀ c e, K.sub c (K.tail c e) = K.src (K.kind c e)
  head_sub : ∀ c e, K.sub c (K.head c e) = K.dst (K.kind c e)
  head_pos : ∀ c e, K.pos c (K.head c e) = K.pos c (K.tail c e) + K.step (K.kind c e)
  cover : ∀ b, ∑ c, ∑ e, (if K.kind c e = b then K.weight c e else 0) = 1

/-- The Hamiltonian of one cluster on its own sites, with each bond multiplied by its weight. -/
def clusterHamiltonian (K : Crystal d ns nb nc m ne) (J : Fin nb → Matrix (Fin 3) (Fin 3) ℝ)
    (c : Fin nc) : Op (Fin m) :=
  ∑ e, ((K.weight c e : ℚ) : ℂ) • bond (K.tail c e) (K.head c e) (J (K.kind c e))
/-- The homomorphism `ρ` does not identify cells at distance at most `2` in every coordinate. -/
def IsLarge {G : Type*} [AddCommGroup G] (ρ : (Fin d → ℤ) →+ G) : Prop :=
  ∀ z : Fin d → ℤ, z ≠ 0 → (∀ i, |z i| ≤ 2) → ρ z ≠ 0

section Edges

variable {G : Type*} [AddCommGroup G]

/-- The two ends of the translate by `x` of a bond. -/
def edge (K : Crystal d ns nb nc m ne) (ρ : (Fin d → ℤ) →+ G) (y : G × Fin nb) :
    (G × Fin ns) × (G × Fin ns) :=
  ((y.1, K.src y.2), (y.1 + ρ (K.step y.2), K.dst y.2))

variable {K : Crystal d ns nb nc m ne} {ρ : (Fin d → ℤ) →+ G}

theorem edge_loopless (hK : K.IsCover) (hρ : IsLarge ρ) (y : G × Fin nb) :
    (K.edge ρ y).1 ≠ (K.edge ρ y).2 := fun h =>
  hρ _ (hK.loopless y.2 (congrArg Prod.snd h))
    (fun i => (hK.step_le y.2 i).trans one_le_two) (left_eq_add.1 (congrArg Prod.fst h))

theorem edge_one_direction (hK : K.IsCover) (hρ : IsLarge ρ) (y y' : G × Fin nb) :
    K.edge ρ y' ≠ ((K.edge ρ y).2, (K.edge ρ y).1) := by
  intro h
  simp only [edge, Prod.mk.injEq] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  refine hρ _ (hK.one_direction y.2 y'.2 h4.symm h2.symm) (fun i => ?_) ?_
  · exact (abs_add_le _ _).trans ((add_le_add (hK.step_le y.2 i) (hK.step_le y'.2 i)).trans_eq
      one_add_one_eq_two)
  · rw [h1, add_assoc] at h3
    rw [map_add]
    exact add_eq_left.1 h3

end Edges

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The coupling tensor of a directed bond of the periodic lattice, and `0` for all other pairs. -/
def pairCoupling (K : Crystal d ns nb nc m ne) (ρ : (Fin d → ℤ) →+ G)
    (J : Fin nb → Matrix (Fin 3) (Fin 3) ℝ) (e : (G × Fin ns) × (G × Fin ns)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ b, if K.edge ρ (e.1.1, b) = e then J b else 0
/-- The spin model of the crystal `K` with couplings `J` on the periodic lattice `G × Fin ns`. -/
def model (K : Crystal d ns nb nc m ne) (hK : K.IsCover) (ρ : (Fin d → ℤ) →+ G) (hρ : IsLarge ρ)
    (J : Fin nb → Matrix (Fin 3) (Fin 3) ℝ) : SpinModel (G × Fin ns) where
  edges := Finset.univ.image (K.edge ρ)
  J := K.pairCoupling ρ J
  B := 0
  loopless := fun _ he => (Finset.mem_image.1 he).elim fun y h => h.2 ▸ edge_loopless hK hρ y
  simple := fun _ he h' => (Finset.mem_image.1 he).elim fun y h => (Finset.mem_image.1 h').elim
    fun y' h2 => edge_one_direction hK hρ y y' (h2.2.trans (by rw [← h.2]))
/-- The homomorphism from `ℤᵈ` to the discrete torus with sides `L i ≥ 1`. -/
def torusHom (L : Fin d → ℕ) : (Fin d → ℤ) →+ ((i : Fin d) → ZMod (L i)) where
  toFun z i := (z i : ZMod (L i))
  map_zero' := funext fun _ => Int.cast_zero
  map_add' _ _ := funext fun _ => Int.cast_add _ _

end Crystal

/-! ## The lattices, clusters and couplings of Table 1

The weights are free in these definitions. `Crystal.IsCover`, which `TableRow` asks for, holds only
if they add up to one on every bond. -/

/-- The triangular lattice with the directed steps `(1,0)`, `(0,1)`, `(1,-1)`, covered by stars of
seven sites. The six spokes have weight `ws` and the six bonds of the rim have weight `wr`. -/
def triangularStar (ws wr : ℚ) : Crystal 2 1 3 1 7 12 where
  src := fun _ => 0
  dst := fun _ => 0
  step := ![![1, 0], ![0, 1], ![1, -1]]
  pos := fun _ => ![![0, 0], ![1, 0], ![0, 1], ![-1, 1], ![-1, 0], ![0, -1], ![1, -1]]
  sub := fun _ _ => 0
  tail := fun _ => ![0, 0, 3, 4, 5, 0, 2, 3, 4, 4, 5, 6]
  head := fun _ => ![1, 2, 0, 0, 0, 6, 1, 2, 3, 5, 6, 1]
  kind := fun _ => ![0, 1, 2, 0, 1, 2, 2, 0, 1, 2, 0, 1]
  weight := fun _ => ![ws, ws, ws, ws, ws, ws, wr, wr, wr, wr, wr, wr]

/-- The square lattice with bonds to nearest neighbours (kinds `0` and `1`) and to next-nearest
neighbours (kinds `2` and `3`), covered by blocks of `3 × 3` sites. The site `(x, y)` of the block
has the number `3 x + y`. The bonds that touch the middle site have the weights `w1c` and `w2c`, the
other bonds have the weights `w1b` and `w2b`. -/
def squareBlock (w1c w1b w2c w2b : ℚ) : Crystal 2 1 4 1 9 20 where
  src := fun _ => 0
  dst := fun _ => 0
  step := ![![1, 0], ![0, 1], ![1, 1], ![1, -1]]
  pos := fun _ => ![![0, 0], ![0, 1], ![0, 2], ![1, 0], ![1, 1], ![1, 2], ![2, 0], ![2, 1], ![2, 2]]
  sub := fun _ _ => 0
  tail := fun _ => ![3, 4, 1, 4, 0, 1, 6, 7, 0, 3, 2, 5, 0, 4, 2, 4, 3, 1, 1, 5]
  head := fun _ => ![4, 5, 4, 7, 1, 2, 7, 8, 3, 6, 5, 8, 4, 8, 4, 6, 7, 5, 3, 7]
  kind := fun _ => ![1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 2, 2, 3, 3, 2, 2, 3, 3]
  weight := fun _ => ![w1c, w1c, w1c, w1c, w1b, w1b, w1b, w1b, w1b, w1b, w1b, w1b, w2c, w2c, w2c,
    w2c, w2b, w2b, w2b, w2b]

/-- The kagome lattice, covered by Stars of David with twelve sites. The six bonds of the inner
hexagon have weight `wi`, the twelve bonds of the outer triangles have weight `wo`. -/
def kagomeStar (wi wo : ℚ) : Crystal 2 3 6 1 12 18 where
  src := ![0, 0, 1, 1, 2, 1]
  dst := ![1, 2, 2, 0, 0, 2]
  step := ![![0, 0], ![0, 0], ![0, 0], ![1, 0], ![0, 1], ![1, -1]]
  pos := fun _ => ![![1, 0], ![0, 1], ![0, 1], ![0, 0], ![0, 0], ![1, 0], ![1, 1], ![0, 1],
    ![-1, 1], ![0, 0], ![1, -1], ![1, 0]]
  sub := fun _ => ![2, 1, 0, 2, 1, 0, 0, 2, 1, 0, 2, 1]
  tail := fun _ => ![1, 2, 3, 4, 4, 5, 1, 0, 2, 1, 8, 8, 9, 9, 10, 4, 5, 11]
  head := fun _ => ![0, 1, 2, 3, 5, 0, 6, 6, 7, 7, 2, 3, 4, 3, 5, 10, 11, 0]
  kind := fun _ => ![5, 0, 4, 2, 3, 1, 3, 4, 1, 2, 3, 5, 0, 1, 4, 5, 0, 2]
  weight := fun _ => ![wi, wi, wi, wi, wi, wi, wo, wo, wo, wo, wo, wo, wo, wo, wo, wo, wo, wo]

/-- The pyrochlore lattice, covered by pairs of tetrahedra with one common site. The bonds of a cell
are the pairs `a < b` of the four sublattices, first in the tetrahedron inside the cell and then in
the other one. The cluster `c` has its common site on the sublattice `c`. Bonds at the common site
have weight `ws`, the other ones have weight `wr`. -/
def pyrochlorePair (ws wr : ℚ) : Crystal 3 4 12 4 7 12 where
  src := ![0, 0, 0, 1, 1, 2, 0, 0, 0, 1, 1, 2]
  dst := ![1, 2, 3, 2, 3, 3, 1, 2, 3, 2, 3, 3]
  step := ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0],
    ![-1, 0, 0], ![0, -1, 0], ![0, 0, -1], ![1, -1, 0], ![1, 0, -1], ![0, 1, -1]]
  pos := ![
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![-1, 0, 0], ![0, -1, 0], ![0, 0, -1]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![1, 0, 0], ![1, -1, 0], ![1, 0, -1]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 1, 0], ![-1, 1, 0], ![0, 1, -1]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 1], ![-1, 0, 1], ![0, -1, 1]]]
  sub := ![![0, 1, 2, 3, 1, 2, 3], ![1, 0, 2, 3, 0, 2, 3], ![2, 0, 1, 3, 0, 1, 3],
    ![3, 0, 1, 2, 0, 1, 2]]
  tail := ![![0, 0, 0, 1, 1, 2, 0, 0, 0, 4, 4, 5], ![1, 1, 1, 0, 0, 2, 4, 4, 4, 0, 0, 5],
    ![1, 1, 1, 2, 2, 0, 4, 4, 4, 5, 5, 0], ![1, 1, 1, 2, 2, 3, 4, 4, 4, 5, 5, 6]]
  head := ![![1, 2, 3, 2, 3, 3, 4, 5, 6, 5, 6, 6], ![0, 2, 3, 2, 3, 3, 0, 5, 6, 5, 6, 6],
    ![2, 0, 3, 0, 3, 3, 5, 0, 6, 0, 6, 6], ![2, 3, 0, 3, 0, 0, 5, 6, 0, 6, 0, 0]]
  kind := fun _ => ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  weight := ![![ws, ws, ws, wr, wr, wr, ws, ws, ws, wr, wr, wr],
    ![ws, wr, wr, ws, ws, wr, ws, wr, wr, ws, ws, wr],
    ![wr, ws, wr, ws, wr, ws, wr, ws, wr, ws, wr, ws],
    ![wr, wr, ws, wr, ws, ws, wr, wr, ws, wr, ws, ws]]

/-- The coupling tensor `diag (x, y, z)`. -/
def xyzCoupling (x y z : ℚ) : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![(x : ℝ), y, z]
/-- The coupling tensor `1 + [D]ₓ` with a Dzyaloshinskii--Moriya vector `D` along `z`. -/
def dmCoupling (D : ℚ) : Matrix (Fin 3) (Fin 3) ℝ := !![1, -(D : ℝ), 0; (D : ℝ), 1, 0; 0, 0, 1]
/-- The couplings of the `J₁`--`J₂` model with `J₁ = 1`. -/
def squareCoupling (J₂ : ℚ) : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ :=
  ![xyzCoupling 1 1 1, xyzCoupling 1 1 1, xyzCoupling J₂ J₂ J₂, xyzCoupling J₂ J₂ J₂]

/-- One row of the table, with the bound `e` for the ground energy per site, the bond sum `s` and
the floor `f = e + s / 4 > 0`. The ground energies of the clusters, which cover the lattice, add up
to at least `e` per site. For every periodic lattice that does not identify cells at distance at
most two (`IsLarge`), `e` bounds the ground energy per site, the bond sum per site is `s`, and the
least sign cost over all single-site rotations at temperature zero is at least `f`. For every
sequence of such lattices the lower limits of the least costs are at least `f` at temperature zero
and `max (0, f - ln 2 / β)` at inverse temperature `β`, which is positive for `β > ln 2 / f`. -/
def TableRow {d ns nb nc m ne : ℕ} (K : Crystal d ns nb nc m ne)
    (J : Fin nb → Matrix (Fin 3) (Fin 3) ℝ) (e s f : ℝ) : Prop :=
  ∃ hK : K.IsCover, f = e + 1 / 4 * s ∧ 0 < f ∧
    e ≤ (∑ c, minEigenvalue (K.clusterHamiltonian J c)) / ns ∧
    (∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (ρ : (Fin d → ℤ) →+ G)
      (hρ : Crystal.IsLarge ρ),
      e ≤ minEigenvalue (K.model hK ρ hρ J).hamiltonian / Fintype.card (G × Fin ns) ∧
      (K.model hK ρ hρ J).bondSum = s ∧
      f ≤ optimalGroundCost (K.model hK ρ hρ J).hamiltonian) ∧
    ∀ (G : ℕ → Type) [∀ k, AddCommGroup (G k)] [∀ k, Fintype (G k)] [∀ k, DecidableEq (G k)]
      (ρ : ∀ k, (Fin d → ℤ) →+ G k) (hρ : ∀ k, Crystal.IsLarge (ρ k)),
      (f : EReal) ≤ Filter.liminf (fun k =>
        (optimalGroundCost (K.model hK (ρ k) (hρ k) J).hamiltonian : EReal)) Filter.atTop ∧
      ∀ β : ℝ, 0 < β →
        ((max 0 (f - Real.log 2 / β) : ℝ) : EReal) ≤ Filter.liminf (fun k =>
          (optimalCost β (K.model hK (ρ k) (hρ k) J).hamiltonian : EReal)) Filter.atTop ∧
        (Real.log 2 / f < β → 0 < Filter.liminf (fun k =>
          (optimalCost β (K.model hK (ρ k) (hρ k) J).hamiltonian : EReal)) Filter.atTop)

end

end SignFloor
