/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib

/-!
# The quantum Monte Carlo sign problem under local rotations: the statements

This file states the main parts of Lemma 1, Theorems 1 to 6 and Table 1, with every definition they
need. It imports only Mathlib. The proofs are in the library `SignFloor`.

Outside the range for which a definition is meant, Lean still gives a value. A quotient by zero, the
logarithm of zero and the least eigenvalue of a matrix without rows are `0`. For `x < 0` Lean has
`√x = 0` and `log x = log |x|`. So free energies and costs have their meaning for Hermitian matrices
with at least one row, `N ≥ 1`, `β > 0` and unitary rotations, and the auxiliary fields for `L ≥ 1`
and `U ≥ 0`. Each statement about energies, free energies or costs has this range in its hypotheses.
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

/-! ## Theorem 1: the floor of a bond under single-site rotations -/
section
variable {V : Type*} [Fintype V] [DecidableEq V]
/-- **Theorem 1 (i).** The two-spin flips of distinct edges sit at disjoint sets of matrix entries,
all at Hamming distance two, and the rotated field term has no entry at this distance. -/
theorem theorem_1_i (M : SpinModel V) (u : V → specialUnitaryGroup (Fin 2) ℂ) :
    (∀ e ∈ M.edges, ∀ f ∈ M.edges, e ≠ f → Disjoint (pairSupport e) (pairSupport f)) ∧
    (∀ e ∈ M.edges, ∀ p ∈ pairSupport e, hammingDist p.1 p.2 = 2) ∧
    (∀ e ∈ M.edges, ∀ s t : Config V, hammingDist s t = 2 →
      rotated (siteRotation u) (bond e.1 e.2 (M.J e)) s t ≠ 0 → (s, t) ∈ pairSupport e) ∧
    (∀ s t : Config V, hammingDist s t = 2 → rotated (siteRotation u) (zeeman M.B) s t = 0)
    := by sorry
/-- **Theorem 1 (ii).** The rotated bond term `h` has two moduli `|h_{00,11}|` and `|h_{01,10}|`
that satisfy two identities. Their sum is half the largest singular value of the block `A`, so at
least half the least one of `J_e`. The full Hamiltonian has the same entries there. -/
theorem theorem_1_ii (M : SpinModel V) (u : V → specialUnitaryGroup (Fin 2) ℂ)
    {e : V × V} (he : e ∈ M.edges) :
    let O := fun i => adjointRotation (u i).1
    let h := rotated ((u e.1).1 ⊗ₖ (u e.2).1) (twoSpin (M.J e))
    let A := block ((O e.1)ᵀ * M.J e * O e.2)
    (∀ i, O i ∈ specialOrthogonalGroup (Fin 3) ℝ ∧
      ∀ μ, (u i).1ᴴ * pauli μ * (u i).1 = ∑ α, (O i μ α : ℂ) • pauli α) ∧
    (∀ s t : Config V, (s, t) ∈ pairSupport e →
      rotated (siteRotation u) M.hamiltonian s t = h (s e.1, s e.2) (t e.1, t e.2)) ∧
    ‖h (0, 0) (1, 1)‖ ^ 2 + ‖h (0, 1) (1, 0)‖ ^ 2 = 1 / 8 * ∑ a, ∑ b, A a b ^ 2 ∧
    ‖h (0, 1) (1, 0)‖ ^ 2 - ‖h (0, 0) (1, 1)‖ ^ 2 = 1 / 4 * A.det ∧
    ‖h (0, 0) (1, 1)‖ + ‖h (0, 1) (1, 0)‖ = 1 / 2 * singularValue A 0 ∧
    1 / 2 * sigmaMin (M.J e) ≤ 1 / 2 * singularValue A 0 := by sorry
/-- **Theorem 1 (ii), equality.** With a singular value decomposition `J = P diag(s₁, s₂, ±s₃) Qᵀ`
the floor is attained if `O₁` sends the third axis to the first column of `P` and `O₂` sends it to
the second column of `Q`. Such rotations exist. -/
theorem theorem_1_ii_equality (J : Matrix (Fin 3) (Fin 3) ℝ) :
    let D := fun ε : ℝ => diagonal ![singularValue J 0, singularValue J 1, ε * singularValue J 2]
    (∃ P ∈ specialOrthogonalGroup (Fin 3) ℝ, ∃ Q ∈ specialOrthogonalGroup (Fin 3) ℝ,
      ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ J = P * D ε * Qᵀ) ∧
    (∀ P ∈ specialOrthogonalGroup (Fin 3) ℝ, ∀ Q ∈ specialOrthogonalGroup (Fin 3) ℝ,
      ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → J = P * D ε * Qᵀ →
      ∀ O₁ ∈ specialOrthogonalGroup (Fin 3) ℝ, ∀ O₂ ∈ specialOrthogonalGroup (Fin 3) ℝ,
        (∀ μ, O₁ μ 2 = P μ 0) → (∀ μ, O₂ μ 2 = Q μ 1) →
        singularValue (block (O₁ᵀ * J * O₂)) 0 = sigmaMin J) ∧
    (∀ P ∈ specialOrthogonalGroup (Fin 3) ℝ, ∀ Q ∈ specialOrthogonalGroup (Fin 3) ℝ,
      ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → J = P * D ε * Qᵀ →
      (∃ u v : specialUnitaryGroup (Fin 2) ℂ,
        (∀ μ, adjointRotation u.1 μ 2 = P μ 0) ∧ ∀ μ, adjointRotation v.1 μ 2 = Q μ 1) ∧
      ∀ u v : specialUnitaryGroup (Fin 2) ℂ,
        (∀ μ, adjointRotation u.1 μ 2 = P μ 0) → (∀ μ, adjointRotation v.1 μ 2 = Q μ 1) →
        ‖rotated (u.1 ⊗ₖ v.1) (twoSpin J) (0, 0) (1, 1)‖
          + ‖rotated (u.1 ⊗ₖ v.1) (twoSpin J) (0, 1) (1, 0)‖ = 1 / 2 * sigmaMin J) := by sorry
/-- **Theorem 1 (iii), isotropic Heisenberg coupling.** For `J = J₀ I` both quantities do not depend
on the rotation. -/
theorem theorem_1_iii_heisenberg (J₀ : ℝ) (u v : specialUnitaryGroup (Fin 2) ℂ) :
    singularValue (block ((adjointRotation u.1)ᵀ * (J₀ • 1) * adjointRotation v.1)) 0 = |J₀| ∧
    ‖rotated (u.1 ⊗ₖ v.1) (twoSpin (J₀ • 1)) (0, 0) (1, 1)‖
      + ‖rotated (u.1 ⊗ₖ v.1) (twoSpin (J₀ • 1)) (0, 1) (1, 0)‖ = |J₀| / 2 := by sorry
/-- **Theorem 1 (iii), XXZ and XYZ couplings.** -/
theorem theorem_1_iii_xyz : (∀ Jp Jz : ℝ, sigmaMin (diagonal ![Jp, Jp, Jz]) = min |Jp| |Jz|) ∧
    (∀ Jx Jy Jz : ℝ, sigmaMin (diagonal ![Jx, Jy, Jz]) = min (min |Jx| |Jy|) |Jz|) := by sorry
/-- **Theorem 1 (iii), Dzyaloshinskii--Moriya couplings.** The tensor `J₀ I + [D]_×` describes
`J₀ S_i · S_j + D · (S_j × S_i)`. Its singular values are `√(J₀² + |D|²)` twice and `|J₀|`, so the
floor of a bond is at least `|J₀| / 2` for every `D`, with arbitrary fields and other bonds. -/
theorem theorem_1_iii_dm : (∀ D v : Fin 3 → ℝ, crossMatrix D *ᵥ v = crossProduct D v) ∧
    (∀ J₀ d : ℝ, J₀ • (1 : Matrix (Fin 3) (Fin 3) ℝ) + crossMatrix ![0, 0, d]
      = !![J₀, -d, 0; d, J₀, 0; 0, 0, J₀]) ∧
    (∀ (i j : V), i ≠ j → ∀ (J₀ : ℝ) (D : Fin 3 → ℝ), bond i j (J₀ • 1 + crossMatrix D)
      = (J₀ : ℂ) • ∑ μ, spin i μ * spin j μ
        + ((D 0 : ℂ) • (spin j 1 * spin i 2 - spin j 2 * spin i 1)
          + (D 1 : ℂ) • (spin j 2 * spin i 0 - spin j 0 * spin i 2)
          + (D 2 : ℂ) • (spin j 0 * spin i 1 - spin j 1 * spin i 0))) ∧
    (∀ (J₀ : ℝ) (D : Fin 3 → ℝ),
      singularValue (J₀ • 1 + crossMatrix D) 0 = √(J₀ ^ 2 + (D 0 ^ 2 + D 1 ^ 2 + D 2 ^ 2)) ∧
      singularValue (J₀ • 1 + crossMatrix D) 1 = √(J₀ ^ 2 + (D 0 ^ 2 + D 1 ^ 2 + D 2 ^ 2)) ∧
      singularValue (J₀ • 1 + crossMatrix D) 2 = |J₀|) ∧
    (∀ (M : SpinModel V) (u : V → specialUnitaryGroup (Fin 2) ℂ), ∀ e ∈ M.edges,
      ∀ (J₀ : ℝ) (D : Fin 3 → ℝ), M.J e = J₀ • 1 + crossMatrix D →
      ∀ s t s' t' : Config V, (s, t) ∈ pairSupport e → (s', t') ∈ pairSupport e →
      s e.1 = 0 → s e.2 = 0 → s' e.1 = 0 → s' e.2 = 1 →
      |J₀| / 2 ≤ ‖rotated (siteRotation u) M.hamiltonian s t‖
        + ‖rotated (siteRotation u) M.hamiltonian s' t'‖) := by sorry
/-- **Theorem 1 (iii), cancellation.** If `J` has rank at most two, as for the XY and Kitaev bonds,
then `σ_min(J) = 0`, and some rotations of the two spins remove both pair flips of this bond. -/
theorem theorem_1_iii_cancellation : (∀ J : Matrix (Fin 3) (Fin 3) ℝ, J.rank ≤ 2 → sigmaMin J = 0 ∧
      ∃ u v : specialUnitaryGroup (Fin 2) ℂ, rotated (u.1 ⊗ₖ v.1) (twoSpin J) (0, 0) (1, 1) = 0 ∧
        rotated (u.1 ⊗ₖ v.1) (twoSpin J) (0, 1) (1, 0) = 0) ∧
    (∀ Jp : ℝ, (diagonal ![Jp, Jp, 0]).rank ≤ 2) ∧
    (∀ K : ℝ, (diagonal ![K, 0, 0]).rank ≤ 2 ∧ (diagonal ![0, K, 0]).rank ≤ 2 ∧
      (diagonal ![0, 0, K]).rank ≤ 2) := by sorry
end

/-! ## Lemma 1: the comparison matrix -/
section
open scoped ComplexOrder
variable {n : Type*} [Fintype n] [DecidableEq n]
/-- **Lemma 1 (i).** For a Hermitian `H` with at least one basis state, `N ≥ 1` sites and a unitary
`U`, the comparison matrix has the smaller quadratic form at the vector of moduli, the smaller
ground energy and, for `β > 0`, the larger partition function. So the costs are nonnegative. -/
theorem lemma_1_i [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) {U : Matrix n n ℂ}
    (hU : U ∈ unitaryGroup n ℂ) {N : ℕ} (hN : 1 ≤ N) :
    (∀ ψ : n → ℂ, (star (fun a => (‖ψ a‖ : ℂ)) ⬝ᵥ
        comparison (rotated U H) *ᵥ fun a => (‖ψ a‖ : ℂ)).re
      ≤ (star ψ ⬝ᵥ rotated U H *ᵥ ψ).re) ∧
    minEigenvalue (comparison (rotated U H)) / N ≤ minEigenvalue H / N ∧
    0 ≤ groundCost N H U ∧
    ∀ β : ℝ, 0 < β → (trace (NormedSpace.exp (-(β : ℂ) • H))).re
        ≤ (trace (NormedSpace.exp (-(β : ℂ) • comparison (rotated U H)))).re ∧
      0 ≤ cost N β H U := by sorry
end

/-! ## Theorem 2: floors for each system and in the thermodynamic limit -/
section
open Matrix Filter
variable {V : Type*} [Fintype V] [DecidableEq V]
/-- **Theorem 2 (i).** At temperature zero the comparison ground energy per site is at most
`-σ̄(H) / 4` for every single-site rotation, so the least cost is at least
`max (0, e₀(H) + σ̄(H) / 4)`. -/
theorem theorem_2_i [Nonempty V] (M : SpinModel V) : (∀ u : V → specialUnitaryGroup (Fin 2) ℂ,
      minEigenvalue (comparison (rotated (siteRotation u) M.hamiltonian)) / Fintype.card V
        ≤ -(1 / 4) * M.bondSum) ∧
    max 0 (minEigenvalue M.hamiltonian / Fintype.card V + 1 / 4 * M.bondSum)
      ≤ optimalGroundCost M.hamiltonian := by sorry
/-- **Theorem 2 (ii), one finite system.** The ceiling from product states, with the binary entropy
`Real.binEntropy` in natural units, and the resulting bounds on the costs. -/
theorem theorem_2_ii [Nonempty V] (M : SpinModel V) {β : ℝ} (hβ : 0 < β) :
    (∀ u : V → specialUnitaryGroup (Fin 2) ℂ,
      freeEnergy (Fintype.card V) β (comparison (rotated (siteRotation u) M.hamiltonian))
        ≤ ⨅ p : Set.Icc (0 : ℝ) 1,
          (-(p.1 ^ 2 / 4) * M.bondSum - 1 / β * Real.binEntropy ((1 + p.1) / 2))) ∧
    minEigenvalue M.hamiltonian / Fintype.card V - Real.log 2 / β
      ≤ freeEnergy (Fintype.card V) β M.hamiltonian ∧
    (∀ u : V → specialUnitaryGroup (Fin 2) ℂ,
      freeEnergy (Fintype.card V) β (comparison (rotated (siteRotation u) M.hamiltonian))
        ≤ minEigenvalue (comparison (rotated (siteRotation u) M.hamiltonian)) / Fintype.card V) ∧
    (∀ u : V → specialUnitaryGroup (Fin 2) ℂ,
      groundCost (Fintype.card V) M.hamiltonian (siteRotation u) - Real.log 2 / β
        ≤ cost (Fintype.card V) β M.hamiltonian (siteRotation u)) ∧
    max 0 (minEigenvalue M.hamiltonian / Fintype.card V + 1 / 4 * M.bondSum - Real.log 2 / β)
      ≤ optimalCost β M.hamiltonian := by sorry
end
section
open Matrix Filter
variable {V : ℕ → Type*} [∀ k, Fintype (V k)] [∀ k, DecidableEq (V k)] [∀ k, Nonempty (V k)]
/-- **Theorem 2 (ii), thermodynamic limit.** The lower limit of the least cost at `β` is at least
`max (0, c - ln 2 / β)`, with the lower limit `c` at temperature zero. -/
theorem theorem_2_ii_limit (M : ∀ k, SpinModel (V k)) :
    let c := liminf (fun k => (optimalGroundCost (M k).hamiltonian : EReal)) atTop
    ∀ β : ℝ, 0 < β → max 0 (c - (Real.log 2 / β : ℝ))
        ≤ liminf (fun k => (optimalCost β (M k).hamiltonian : EReal)) atTop ∧
      ((Real.log 2 / β : ℝ) < c →
        0 < liminf (fun k => (optimalCost β (M k).hamiltonian : EReal)) atTop) := by sorry
/-- **Theorem 2 (iii).** Anderson's bound. If the Hamiltonians are sums of Hermitian cluster terms
whose least eigenvalues add up to at least `e` per site, and the bond sums are at least `s`, both up
to an error that tends to zero, then the lower limits of the least costs are at least `e + s / 4`
and `e + s / 4 - ln 2 / β`. Without any error the first bound holds for each system. -/
theorem theorem_2_iii (M : ∀ k, SpinModel (V k)) {ι : ℕ → Type*} (A : ∀ k, Finset (ι k))
    (h : ∀ k, ι k → Op (V k)) (e s : ℝ) (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (nhds 0))
    (hherm : ∀ k, ∀ a ∈ A k, (h k a).IsHermitian)
    (hcover : ∀ k, (M k).hamiltonian = ∑ a ∈ A k, h k a)
    (he : ∀ k, e - δ k ≤ (∑ a ∈ A k, minEigenvalue (h k a)) / Fintype.card (V k))
    (hs : ∀ k, s - δ k ≤ (M k).bondSum) :
    (∀ k, e - δ k ≤ minEigenvalue (M k).hamiltonian / Fintype.card (V k)) ∧
    ((∀ k, δ k = 0) →
      ((e + 1 / 4 * s : ℝ) : EReal) ≤ ⨅ k, (optimalGroundCost (M k).hamiltonian : EReal) ∧
      ⨅ k, (optimalGroundCost (M k).hamiltonian : EReal)
        ≤ liminf (fun k => (optimalGroundCost (M k).hamiltonian : EReal)) atTop) ∧
    ((e + 1 / 4 * s : ℝ) : EReal)
      ≤ liminf (fun k => (optimalGroundCost (M k).hamiltonian : EReal)) atTop ∧
    ∀ β : ℝ, 0 < β → ((max 0 (e + 1 / 4 * s - Real.log 2 / β) : ℝ) : EReal)
        ≤ liminf (fun k => (optimalCost β (M k).hamiltonian : EReal)) atTop ∧
      (0 < e + 1 / 4 * s → Real.log 2 / (e + 1 / 4 * s) < β →
        0 < liminf (fun k => (optimalCost β (M k).hamiltonian : EReal)) atTop) := by sorry
end

/-! ## Table 1: the four frustrated lattices -/
section
open Matrix Filter
open Crystal
/-- The lattices of the table include all tori with sides at least three. -/
theorem table_1_tori {d : ℕ} {L : Fin d → ℕ} (hL : ∀ i, 3 ≤ L i) : IsLarge (torusHom L) := by sorry
/-- **Table 1**, all twenty rows with the printed numbers. The arguments of a row are the lattice
with its cluster weights, the couplings, the bound `e`, the bond sum `s` and the floor `f`, in units
of `J` or `J₁`. For the square lattice `J₂ / J₁` is `0.4`, `0.5`, `0.6`, `0.65`, `0.7`, `1`. -/
theorem table_1 :
    TableRow (triangularStar 0.38 0.12) (fun _ => xyzCoupling 1 1 1) (-0.6342) 3 0.1158 ∧
    TableRow (triangularStar 0.38 0.12) (fun _ => xyzCoupling 1 1 0.8) (-0.5927) 2.4 0.0073 ∧
    TableRow (triangularStar 0.38 0.12) (fun _ => xyzCoupling 1 1 1.2) (-0.6773) 3 0.0727 ∧
    TableRow (triangularStar 0.38 0.12) (fun _ => xyzCoupling 1 0.9 0.8) (-0.5713) 2.4 0.0287 ∧
    TableRow (triangularStar 0.38 0.12) (fun _ => dmCoupling 0.2) (-0.6754) 3 0.0746 ∧
    TableRow (triangularStar 0.37 0.13) (fun _ => dmCoupling 0.4) (-0.7408) 3 0.0092 ∧
    TableRow (pyrochlorePair 0.37 0.13) (fun _ => xyzCoupling 1 1 1) (-0.5651) 3 0.1849 ∧
    TableRow (pyrochlorePair 0.37 0.13) (fun _ => xyzCoupling 1 1 0.8) (-0.5279) 2.4 0.0721 ∧
    TableRow (pyrochlorePair 0.37 0.13) (fun _ => xyzCoupling 1 1 1.2) (-0.6033) 3 0.1467 ∧
    TableRow (pyrochlorePair 0.36 0.14) (fun _ => xyzCoupling 1 1 1.5) (-0.6682) 3 0.0818 ∧
    TableRow (pyrochlorePair 0.37 0.13) (fun _ => xyzCoupling 1 0.9 0.8) (-0.5090) 2.4 0.0910 ∧
    TableRow (pyrochlorePair 0.36 0.14) (fun _ => dmCoupling 0.2) (-0.6014) 3 0.1486 ∧
    TableRow (pyrochlorePair 0.35 0.15) (fun _ => dmCoupling 0.4) (-0.6606) 3 0.0894 ∧
    TableRow (kagomeStar 0.4 0.3) (fun _ => xyzCoupling 1 1 1) (-0.4729) 2 0.0271 ∧
    TableRow (squareBlock 0.40 0.05 0.25 0.25) (squareCoupling 0.40) (-0.5714) 2.8 0.1286 ∧
    TableRow (squareBlock 0.34 0.08 0.25 0.25) (squareCoupling 0.50) (-0.5563) 3 0.1937 ∧
    TableRow (squareBlock 0.34 0.08 0.35 0.15) (squareCoupling 0.60) (-0.5453) 3.2 0.2547 ∧
    TableRow (squareBlock 0.34 0.08 0.35 0.15) (squareCoupling 0.65) (-0.5623) 3.3 0.2627 ∧
    TableRow (squareBlock 0.34 0.08 0.35 0.15) (squareCoupling 0.70) (-0.5922) 3.4 0.2578 ∧
    TableRow (squareBlock 0.28 0.11 0.45 0.05) (squareCoupling 1) (-0.7962) 4 0.2038 := by sorry
/-- The inverse temperatures of the abstract, in units of `1 / J`. -/
theorem table_1_temperatures : Real.log 2 / (579 / 5000) < 5.99 ∧ Real.log 2 / (271 / 10000) < 25.58
    := by sorry
end

/-! ## Theorem 3: rotations of clusters -/
section
variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
/-- **Theorem 3 (i).** The exact multi-bond Bloch--Gram identity for two clusters of any size, any
Heisenberg couplings between them and any cluster unitaries. -/
theorem theorem_3_i (J : A → B → ℝ) {UA : Op A} {UB : Op B}
    (hA : UA ∈ unitaryGroup (Config A) ℂ) (hB : UB ∈ unitaryGroup (Config B) ℂ) :
    1 / (2 ^ Fintype.card A * 2 ^ Fintype.card B) * frobeniusSq (flipPart J UA UB)
      = 1 / 16 * ∑ a, ∑ a', ∑ b, ∑ b', J a b * J a' b' *
        trace (((if a = a' then 1 else 0) - gram UA a a')
          * ((if b = b' then 1 else 0) - gram UB b b')ᵀ) := by sorry
/-- **Theorem 3 (ii).** If the bonds between the clusters form a matching, the weight is a sum of
diagonal Gram terms and a nonnegative quadratic term. So it is at least `(1/16) ∑ J²`, and it equals
`(3/16) ∑ J²` if the diagonal blocks vanish at both ends of every bond. -/
theorem theorem_3_ii (J : A → B → ℝ) {UA : Op A} {UB : Op B}
    (hA : UA ∈ unitaryGroup (Config A) ℂ) (hB : UB ∈ unitaryGroup (Config B) ℂ)
    (hJ : ∀ a b a' b', J a b ≠ 0 → J a' b' ≠ 0 → (a = a' ↔ b = b')) :
    1 / (2 ^ Fintype.card A * 2 ^ Fintype.card B) * frobeniusSq (flipPart J UA UB)
      = 1 / 16 * ((∑ a, ∑ b, J a b ^ 2 * (3 - trace (gram UA a a) - trace (gram UB b b)))
        + 1 / (2 ^ Fintype.card A * 2 ^ Fintype.card B) * ∑ α, ∑ β,
          (∑ a, ∑ b, J a b * (bloch UA a α ⬝ᵥ bloch UB b β)) ^ 2) ∧
    1 / 16 * ∑ a, ∑ b, J a b ^ 2 * (3 - trace (gram UA a a) - trace (gram UB b b))
      ≤ 1 / (2 ^ Fintype.card A * 2 ^ Fintype.card B) * frobeniusSq (flipPart J UA UB) ∧
    1 / 16 * ∑ a, ∑ b, J a b ^ 2
      ≤ 1 / 16 * ∑ a, ∑ b, J a b ^ 2 * (3 - trace (gram UA a a) - trace (gram UB b b)) ∧
    ((∀ a b, J a b ≠ 0 → gram UA a a = 0 ∧ gram UB b b = 0) →
      1 / (2 ^ Fintype.card A * 2 ^ Fintype.card B) * frobeniusSq (flipPart J UA UB)
        = 3 / 16 * ∑ a, ∑ b, J a b ^ 2) := by sorry
/-- **Theorem 3 (iii).** Two dimers with shared-vertex fans. With the Fourier basis on the first
dimer, the computational basis on the second and `J ≠ 0`, the weights are `J²/12 < 2J²/16` and
`J²/6 < 3J²/16`. For all bases of the two dimers the Gram matrix of the total spin has trace at most
`3`, and both weights are at least `J²/16`. -/
theorem theorem_3_iii : dftBasis ∈ unitaryGroup (Config (Fin 2)) ℂ ∧
    ∑ a, ∑ a', gram dftBasis a a' = diagonal ![4 / 3, 4 / 3, 0] ∧
    trace (∑ a, ∑ a', gram dftBasis a a') = 8 / 3 ∧
    (∀ J : ℝ, J ≠ 0 → 1 / 16 * frobeniusSq (flipPart (fanTwo J) dftBasis 1) = 1 / 12 * J ^ 2 ∧
      1 / 12 * J ^ 2 < 2 / 16 * J ^ 2 ∧
      1 / 16 * frobeniusSq (flipPart (fanThree J) dftBasis 1) = 1 / 6 * J ^ 2 ∧
      1 / 6 * J ^ 2 < 3 / 16 * J ^ 2) ∧
    (∀ UA ∈ unitaryGroup (Config (Fin 2)) ℂ, trace (∑ a, ∑ a', gram UA a a') ≤ 3) ∧
    ∀ J : ℝ, ∀ UA ∈ unitaryGroup (Config (Fin 2)) ℂ, ∀ UB ∈ unitaryGroup (Config (Fin 2)) ℂ,
      1 / 16 * J ^ 2 ≤ 1 / 16 * frobeniusSq (flipPart (fanTwo J) UA UB) ∧
      1 / 16 * J ^ 2 ≤ 1 / 16 * frobeniusSq (flipPart (fanThree J) UA UB) := by sorry
/-- **Theorem 3 (iv), the floor.** Let `h` be the matrix of a single rotated bond with only the entries that change
both clusters. The normalized sum of the moduli of all entries of `h` is at least the normalized trace norm of `h`, and
this is at least `|J| max (Tr K / 8, ‖K‖ / 4) ≥ |J| / 8`.
The two witnesses of the proof are a Hermitian unitary matrix and `W(M)` with the stated norm. -/
theorem theorem_3_iv {UA : Op A} {UB : Op B} (hA : UA ∈ unitaryGroup (Config A) ℂ)
    (hB : UB ∈ unitaryGroup (Config B) ℂ) (a : A) (b : B) (J : ℝ) :
    let h := flipPart (singleBond a b J) UA UB
    let d : ℝ := 2 ^ Fintype.card A * 2 ^ Fintype.card B
    let K := (1 - gram UA a a) * (1 - gram UB b b)
    singularValue K 0 = ‖toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) K‖ ∧
    1 / d * traceNorm h ≤ 1 / d * entryNorm h ∧
    |J| * max (1 / 8 * trace K) (1 / 4 * singularValue K 0) ≤ 1 / d * traceNorm h ∧
    1 / 8 * |J| ≤ |J| * max (1 / 8 * trace K) (1 / 4 * singularValue K 0) ∧
    (swapWitness UA UB a b).IsHermitian ∧ swapWitness UA UB a b * swapWitness UA UB a b = 1 ∧
    swapWitness UA UB a b ∈ unitaryGroup (Config A × Config B) ℂ ∧
    ∀ M : Matrix (Fin 3) (Fin 3) ℝ, opNorm (pauliWitness UA UB a b M)
      = singularValue M 0 + singularValue M 1 + singularValue M 2 := by sorry
/-- **Theorem 3 (iv), the Fourier basis.** With the Fourier basis on one dimer and the computational
basis on the other, let `h` be the matrix of a single bond with `J ≠ 0` with only the entries that change both dimers.
It has the nonzero eigenvalues `±√5/6 |J|`, four times each, and `±√2/6 |J|`, twice each. So the normalized trace norm
of `h` is `(2√5 + √2)/24 |J|`, and its infimum over all bases of the two dimers is below `|J|/4`. -/
theorem theorem_3_iv_fourier (a b : Fin 2) : dftBasis ∈ unitaryGroup (Config (Fin 2)) ℂ ∧
    (∀ J : ℝ, 1 / 16 * traceNorm (flipPart (singleBond a b J) dftBasis (1 : Op (Fin 2)))
      = (2 * √5 + √2) / 24 * |J|) ∧
    ∀ J : ℝ, J ≠ 0 → (2 * √5 + √2) / 24 * |J| < 1 / 4 * |J| ∧
      (∃ h : (flipPart (singleBond a b J) dftBasis (1 : Op (Fin 2))).IsHermitian,
        (Finset.univ.filter fun i => h.eigenvalues i = √5 / 6 * |J|).card = 4 ∧
        (Finset.univ.filter fun i => h.eigenvalues i = -(√5 / 6 * |J|)).card = 4 ∧
        (Finset.univ.filter fun i => h.eigenvalues i = √2 / 6 * |J|).card = 2 ∧
        (Finset.univ.filter fun i => h.eigenvalues i = -(√2 / 6 * |J|)).card = 2 ∧
        ∀ i, h.eigenvalues i ≠ 0 → h.eigenvalues i = √5 / 6 * |J| ∨
          h.eigenvalues i = -(√5 / 6 * |J|) ∨ h.eigenvalues i = √2 / 6 * |J| ∨
          h.eigenvalues i = -(√2 / 6 * |J|)) ∧
      (⨅ U : unitaryGroup (Config (Fin 2)) ℂ × unitaryGroup (Config (Fin 2)) ℂ,
        1 / 16 * traceNorm (flipPart (singleBond a b J) U.1.1 U.2.1)) < 1 / 4 * |J| := by sorry
end
section
/-- **Theorem 3 (v), orthogonal dimers.** The product `S` of singlets is an eigenvector of `H`, and
its coordinate vector in the singlet-triplet bases is one of the comparison matrix, both with energy
`-3/8 J_d` per site. The cost of these bases vanishes if this is the ground energy of both matrices,
and is positive if it is the ground energy of `H` and the comparison matrix has a lower one. -/
theorem theorem_3_v_dimers {D K : Type*} [Fintype D] [DecidableEq D] [Nonempty D] [Fintype K]
    (Jd : ℝ) (J' : K → ℝ) (A : K → D) (B : K → D × Fin 2) (hB : ∀ k, (B k).1 ≠ A k) :
    let H := dimerHamiltonian Jd J' A B
    let U := stTotal D
    let S := singletProduct D
    let N := Fintype.card (D × Fin 2)
    H.IsHermitian ∧ U ∈ unitaryGroup (Config (D × Fin 2)) ℂ ∧
    ∑ s, ‖S s‖ ^ 2 = 1 ∧ (∀ m μ, dimerSpin m μ *ᵥ S = 0) ∧
    H *ᵥ S = ((-(3 / 8) * Jd * N : ℝ) : ℂ) • S ∧
    Uᴴ *ᵥ S = Pi.single (zeroConfig D) 1 ∧
    comparison (rotated U H) *ᵥ (Uᴴ *ᵥ S) = ((-(3 / 8) * Jd * N : ℝ) : ℂ) • (Uᴴ *ᵥ S) ∧
    (minEigenvalue H = -(3 / 8) * Jd * N →
      minEigenvalue (comparison (rotated U H)) = -(3 / 8) * Jd * N → groundCost N H U = 0) ∧
    (minEigenvalue H = -(3 / 8) * Jd * N →
      minEigenvalue (comparison (rotated U H)) / N < -(3 / 8) * Jd → 0 < groundCost N H U)
    := by sorry
end

/-! ## Theorem 4: rotations of orbitals in the Hubbard model -/
section
open scoped ComplexOrder
variable {M : ℕ}
/-- The rotated interaction: a unitary operator `G` on the Fock space carries out the substitution
of the orbitals, turns the Hubbard Hamiltonian into the one with the tensor `V_{pq;rs}`, and keeps
the particle numbers of both spin directions. So for Hermitian `T` and `β > 0` the free energy of
every sector with at most `M` particles of each spin direction is unchanged. -/
theorem theorem_4_rotation (T : Matrix (Fin M) (Fin M) ℂ) (U : ℝ) {u v : Matrix (Fin M) (Fin M) ℂ}
    (hu : u ∈ unitaryGroup (Fin M) ℂ) (hv : v ∈ unitaryGroup (Fin M) ℂ) :
    (∃ G ∈ unitaryGroup (Config (Mode M)) ℂ,
      (∀ i, rotated G (annihilate (up i)) = ∑ p, u i p • annihilate (up p))
        ∧ (∀ i, rotated G (annihilate (down i)) = ∑ p, v i p • annihilate (down p))
        ∧ rotated G (hubbard T U) = orbitalHubbard T U u v
        ∧ ∀ a b s t, G s t ≠ 0 → (InSector a b s ↔ InSector a b t))
      ∧ ∀ (a b : ℕ) (β : ℝ), T.IsHermitian → 1 ≤ M → a ≤ M → b ≤ M → 0 < β →
        freeEnergy M β (restrict (InSector a b) (orbitalHubbard T U u v))
          = freeEnergy M β (restrict (InSector a b) (hubbard T U)) := by sorry
/-- **Theorem 4 (i).** The exact identity for the weight of the entries of the interaction tensor
that change both pairs of orbitals, for `M ≥ 1`. -/
theorem theorem_4_i (hM : 1 ≤ M) (U : ℝ) {u v : Matrix (Fin M) (Fin M) ℂ}
    (hu : u ∈ unitaryGroup (Fin M) ℂ) (hv : v ∈ unitaryGroup (Fin M) ℂ) :
    twoFlipWeight U u v = U ^ 2 * M * (1 - participation u - participation v) + diagonalWeight U u v
    := by sorry
/-- **Theorem 4 (ii).** The weight of all off-diagonal entries of the interaction tensor, its lower
bound, and the case in which it vanishes. -/
theorem theorem_4_ii (hM : 1 ≤ M) (U : ℝ) {u v : Matrix (Fin M) (Fin M) ℂ}
    (hu : u ∈ unitaryGroup (Fin M) ℂ) (hv : v ∈ unitaryGroup (Fin M) ℂ) :
    diagonalWeight U u v ≤ U ^ 2 * M * min (participation u) (participation v)
      ∧ offDiagonalWeight U u v = U ^ 2 * M - diagonalWeight U u v
      ∧ U ^ 2 * M * (1 - min (participation u) (participation v)) ≤ offDiagonalWeight U u v
      ∧ (U ≠ 0 → (offDiagonalWeight U u v = 0 ↔ min (participation u) (participation v) = 1))
      ∧ (min (participation u) (participation v) = 1 ↔ IsMonomial u ∧ IsMonomial v) := by sorry
/-- **Theorem 4 (iv).** Let `M ≥ 1`, `β > 0`, and take a sector with at most `M` particles of each
spin direction. If the cost of the localized basis is positive, then it stays positive while
`1 - min (IPR u) (IPR v) < δ` for some `δ > 0`, and on the complement the interaction tensor has
off-diagonal weight at least `δ U² M`. -/
theorem theorem_4_iv (hM : 1 ≤ M) {T : Matrix (Fin M) (Fin M) ℂ} (hT : T.IsHermitian) (U : ℝ)
    {a b : ℕ} (ha : a ≤ M) (hb : b ≤ M) {β : ℝ} (hβ : 0 < β) :
    (∀ u ∈ unitaryGroup (Fin M) ℂ, ∀ v ∈ unitaryGroup (Fin M) ℂ,
      ∀ m ∈ unitaryGroup (Fin M) ℂ, ∀ m' ∈ unitaryGroup (Fin M) ℂ, IsMonomial m → IsMonomial m' →
        orbitalCost T U a b β (u * m) (v * m') = orbitalCost T U a b β u v)
      ∧ (0 < orbitalCost T U a b β 1 1 → ∃ δ : ℝ, 0 < δ
        ∧ (∀ u ∈ unitaryGroup (Fin M) ℂ, ∀ v ∈ unitaryGroup (Fin M) ℂ,
          1 - min (participation u) (participation v) < δ → 0 < orbitalCost T U a b β u v)
        ∧ (∀ u ∈ unitaryGroup (Fin M) ℂ, ∀ v ∈ unitaryGroup (Fin M) ℂ,
          δ ≤ 1 - min (participation u) (participation v) → δ * U ^ 2 * M ≤ offDiagonalWeight U u v)
        ∧ (∀ u ∈ unitaryGroup (Fin M) ℂ, ∀ v ∈ unitaryGroup (Fin M) ℂ,
          participation u + participation v ≤ 1 - δ → δ * U ^ 2 * M ≤ twoFlipWeight U u v))
    := by sorry
/-- **Theorem 4 (iv), the example.** For `t ≥ 0` and `U ≥ 0`, on the cycle with four sites and
hopping `-t`, there are orbitals with inverse participation ratio `1 / 2` and cost zero in every
sector with at most four particles of each spin direction and at every temperature `β > 0`, although
the interaction has the off-diagonal weight `2 U² > 0` for `U > 0`. -/
theorem theorem_4_iv_square {t U : ℝ} (ht : 0 ≤ t) (hU : 0 ≤ U) :
    squareUp ∈ unitaryGroup (Fin 4) ℂ ∧ squareDown ∈ unitaryGroup (Fin 4) ℂ ∧
    participation squareUp = 1 / 2 ∧ participation squareDown = 1 / 2 ∧
    offDiagonalWeight U squareUp squareDown = 2 * U ^ 2 ∧
    (0 < U → 0 < offDiagonalWeight U squareUp squareDown) ∧
    (∀ s s', s ≠ s' → orbitalHubbard (squareHopping t) U squareUp squareDown s s' ≤ 0) ∧
    ∀ (a b : ℕ) (β : ℝ), a ≤ 4 → b ≤ 4 → 0 < β →
      orbitalCost (squareHopping t) U a b β squareUp squareDown = 0 := by sorry
end

/-! ## Theorem 5: auxiliary fields -/
section
open Matrix MeasureTheory Filter Topology ProbabilityTheory
variable {M : ℕ}
/-- **Theorem 5**, the identities with `L ≥ 1` slices and Gaussian fields. Up to the factor
`e^{β M (U/4 - μ)}`, the partition function at `+U` is the integral of the weight, and the one at
`-U` is the integral of its modulus. -/
theorem theorem_5_slices (T : Matrix (Fin M) (Fin M) ℝ) {β U : ℝ} (hβ : 0 ≤ β) (hU : 0 ≤ U)
    (μ : ℝ) {L : ℕ} (hL : 1 ≤ L) :
    Integrable (fieldWeight T μ (β / L) (√(β / L * U))) (gaussianField L M)
      ∧ slicedPartitionFunction T β μ U L = Complex.exp (β * M * (U / 4 - μ))
        * ∫ φ, fieldWeight T μ (β / L) (√(β / L * U)) φ ∂gaussianField L M
      ∧ (∀ φ : Fin L → Fin M → ℝ, conjugate (propagator T μ (β / L) (√(β / L * U)) φ)
        = propagator T μ (β / L) (√(β / L * U)) (-φ))
      ∧ (∀ φ : Fin L → Fin M → ℝ, ((‖fieldWeight T μ (β / L) (√(β / L * U)) φ‖ : ℝ) : ℂ)
        = det (1 + propagator T μ (β / L) (√(β / L * U)) φ)
          * det (1 + conjugate (propagator T μ (β / L) (√(β / L * U)) φ)))
      ∧ (modulusPartitionFunction T β μ U L : ℂ) = slicedPartitionFunction T β μ (-U) L := by sorry
/-- **Theorem 5**, the limit of infinitely many slices. -/
theorem theorem_5_limit (T : Matrix (Fin M) (Fin M) ℝ) {β U : ℝ} (hβ : 0 ≤ β) (hU : 0 ≤ U) (μ : ℝ) :
    Tendsto (fun L : ℕ => slicedPartitionFunction T β μ U L) atTop (𝓝 (partitionFunction T β μ U))
      ∧ Tendsto (fun L : ℕ => (modulusPartitionFunction T β μ U L : ℂ)) atTop
        (𝓝 (partitionFunction T β μ (-U))) := by sorry
/-- **Theorem 5.** For `M ≥ 1`, a symmetric `T`, `β > 0` and `U ≥ 0`, the sign cost of the charge
field is the difference of the free energies at `+U` and `-U`, and it is nonnegative. -/
theorem theorem_5_cost (hM : 1 ≤ M) {T : Matrix (Fin M) (Fin M) ℝ} (hT : T.IsSymm) {β U : ℝ}
    (hβ : 0 < β) (hU : 0 ≤ U) (μ : ℝ) :
    fieldCost T β μ U = grandFreeEnergy T β μ U - grandFreeEnergy T β μ (-U) ∧ 0 ≤ fieldCost T β μ U
    := by sorry
/-- **Theorem 5**, bipartite lattices at `μ = 0`, with `M ≥ 1`, a symmetric `T`, `β > 0` and
`U ≥ 0`: the weight is nonnegative and the cost vanishes. -/
theorem theorem_5_bipartite (hM : 1 ≤ M) {T : Matrix (Fin M) (Fin M) ℝ} (hT : T.IsSymm)
    {c : Fin M → Bool} (hc : ∀ i j, T i j ≠ 0 → c i ≠ c j) {β U : ℝ} (hβ : 0 < β) (hU : 0 ≤ U) :
    (∀ (L : ℕ) (φ : Fin L → Fin M → ℝ), fieldWeight T 0 (β / L) (√(β / L * U)) φ
        = ((‖fieldWeight T 0 (β / L) (√(β / L * U)) φ‖ : ℝ) : ℂ))
      ∧ (∀ L : ℕ, 1 ≤ L → slicedPartitionFunction T β 0 U L = slicedPartitionFunction T β 0 (-U) L)
      ∧ partitionFunction T β 0 U = partitionFunction T β 0 (-U)
      ∧ fieldCost T β 0 U = 0 := by sorry
end

/-! ## Theorem 6: families of Hamiltonians -/
section
open Matrix Filter Topology
open scoped ComplexOrder
variable {n : Type*} [Fintype n] [DecidableEq n]
/-- **Theorem 6 (i).** For Hermitian `H₀`, `H₁`, `N ≥ 1` and `H(g) = H₀ + g H₁` the ground energy
density is concave and Lipschitz with constant `‖H₁‖_op / N`, and the supremum of the comparison
ground energy densities over a group `G` of unitaries is Lipschitz with constant `‖H₁‖_F / N`. -/
theorem theorem_6_i [Nonempty n] {H₀ H₁ : Matrix n n ℂ} (h₀ : H₀.IsHermitian)
    (h₁ : H₁.IsHermitian) (G : Subgroup (unitaryGroup n ℂ)) {N : ℕ} (hN : 1 ≤ N) :
    ConcaveOn ℝ Set.univ (familyEnergy N H₀ H₁) ∧
    (∀ g g' : ℝ, |familyEnergy N H₀ H₁ g - familyEnergy N H₀ H₁ g'| ≤ opNorm H₁ / N * |g - g'|) ∧
    (∀ g g' : ℝ, |familyCeiling G N H₀ H₁ g - familyCeiling G N H₀ H₁ g'|
      ≤ frobeniusNorm H₁ / N * |g - g'|) ∧
    (∀ U ∈ unitaryGroup n ℂ, ∀ g g' : ℝ, frobeniusNorm (comparison (rotated U (H₀ + (g : ℂ) • H₁))
        - comparison (rotated U (H₀ + (g' : ℂ) • H₁))) ≤ frobeniusNorm H₁ * |g - g'|) ∧
    frobeniusNorm H₁ ≤ √(Fintype.card n) * opNorm H₁ := by sorry
/-- **Theorem 6 (ii).** A cusp of the ground energy density at `g_c` is inherited by the infimum of
the costs, if the jump of the slope of the supremum `familyCeiling` is smaller, in particular if
this supremum is differentiable. -/
theorem theorem_6_ii [Nonempty n] {H₀ H₁ : Matrix n n ℂ} (h₀ : H₀.IsHermitian)
    (h₁ : H₁.IsHermitian) (G : Subgroup (unitaryGroup n ℂ)) {N : ℕ} (hN : 1 ≤ N) :
    (∀ g, familyCost G N H₀ H₁ g = familyEnergy N H₀ H₁ g - familyCeiling G N H₀ H₁ g) ∧
    ∀ gc a b : ℝ, HasDerivWithinAt (familyEnergy N H₀ H₁) a (Set.Iic gc) gc →
      HasDerivWithinAt (familyEnergy N H₀ H₁) b (Set.Ici gc) gc → b - a < 0 →
      (∀ a' b' : ℝ, HasDerivWithinAt (familyCeiling G N H₀ H₁) a' (Set.Iic gc) gc →
        HasDerivWithinAt (familyCeiling G N H₀ H₁) b' (Set.Ici gc) gc → b - a < b' - a' →
        HasDerivWithinAt (familyCost G N H₀ H₁) (a - a') (Set.Iic gc) gc ∧
        HasDerivWithinAt (familyCost G N H₀ H₁) (b - b') (Set.Ici gc) gc ∧
        (b - b') - (a - a') < 0 ∧ ¬ DifferentiableAt ℝ (familyCost G N H₀ H₁) gc) ∧
      (DifferentiableAt ℝ (familyCeiling G N H₀ H₁) gc →
        (∃ c d : ℝ, HasDerivWithinAt (familyCost G N H₀ H₁) c (Set.Iic gc) gc ∧
          HasDerivWithinAt (familyCost G N H₀ H₁) d (Set.Ici gc) gc ∧ d - c = b - a) ∧
        ¬ DifferentiableAt ℝ (familyCost G N H₀ H₁) gc) := by sorry
end
end
end SignFloor
