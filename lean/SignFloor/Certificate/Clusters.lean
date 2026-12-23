/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SignFloor.Certificate.Dm
public import SignFloor.Certificate.Sector
public import SignFloor.Lattice.Embed

/-!
# Certificates for the clusters of a crystal
-/

@[expose] public section

open Matrix

namespace SignFloor.Certificate

deriving instance DecidableEq for IntEdge

/-- The edge with its smaller end first. -/
def IntEdge.sorted (e : IntEdge) : IntEdge := if e.t ≤ e.h then e else ⟨e.h, e.t, e.a, e.b, e.z⟩

theorem edgeValue_sorted (e : IntEdge) (x y : ℕ) : edgeValue e.sorted x y = edgeValue e x y := by
  unfold IntEdge.sorted
  split_ifs
  · rfl
  · unfold edgeValue parallel
    have h1 : Nat.beq (x / 2 ^ e.h % 2) (x / 2 ^ e.t % 2)
        = Nat.beq (x / 2 ^ e.t % 2) (x / 2 ^ e.h % 2) := by
      rw [Bool.eq_iff_iff, Nat.beq_eq, Nat.beq_eq, eq_comm]
    simp only [h1, Nat.xor_comm (2 ^ e.h) (2 ^ e.t)]

theorem Represents.of_perm {m : ℕ} {E E' : List IntEdge} {H : Op (Fin m)} (h : Represents E H)
    (hp : (E'.map IntEdge.sorted).Perm (E.map IntEdge.sorted)) : Represents E' H := by
  intro x hx y hy
  rw [h x hx y hy]
  have h1 : ∀ l : List IntEdge, (l.map fun e => edgeValue e x y)
      = (l.map IntEdge.sorted).map fun e => edgeValue e x y := fun l => by
    rw [List.map_map]
    exact List.map_congr_left fun e _ => (edgeValue_sorted e x y).symm
  rw [h1 E, h1 E', (hp.map _).sum_eq]

section Crystal

variable {d ns nb nc m ne : ℕ} (K : Crystal d ns nb nc m ne)

/-- The natural number that is equal to a nonnegative integer, given as a rational number. -/
def toNatural (q : ℚ) : ℕ := q.num.toNat

/-- The integer edges of a cluster with diagonal couplings. -/
def xyzEdges (x y z : Fin nb → ℚ) (c : Fin nc) : List IntEdge :=
  List.ofFn fun e => ⟨K.tail c e, K.head c e,
    toNatural (10000 * K.weight c e * (x (K.kind c e) - y (K.kind c e))),
    toNatural (10000 * K.weight c e * (x (K.kind c e) + y (K.kind c e))),
    toNatural (10000 * K.weight c e * z (K.kind c e))⟩

/-- The matrix elements of the clusters are natural numbers, and the edges of every cluster are the
edges of the certificate up to their order. -/
def XyzMatch (x y z : Fin nb → ℚ) (E : List IntEdge) : Prop :=
  ∀ c, (∀ e, K.tail c e ≠ K.head c e
    ∧ (toNatural (10000 * K.weight c e * (x (K.kind c e) - y (K.kind c e))) : ℚ)
      = 10000 * K.weight c e * (x (K.kind c e) - y (K.kind c e))
    ∧ (toNatural (10000 * K.weight c e * (x (K.kind c e) + y (K.kind c e))) : ℚ)
      = 10000 * K.weight c e * (x (K.kind c e) + y (K.kind c e))
    ∧ (toNatural (10000 * K.weight c e * z (K.kind c e)) : ℚ)
      = 10000 * K.weight c e * z (K.kind c e))
    ∧ (E.map IntEdge.sorted).Perm ((xyzEdges K x y z c).map IntEdge.sorted)

instance (x y z : Fin nb → ℚ) (E : List IntEdge) : Decidable (XyzMatch K x y z E) := by
  unfold XyzMatch
  infer_instance

variable {K}

theorem clusterHamiltonian_isHermitian {J : Fin nb → Matrix (Fin 3) (Fin 3) ℝ} {c : Fin nc}
    (h : ∀ e, K.tail c e ≠ K.head c e) : (K.clusterHamiltonian J c).IsHermitian := by
  unfold Crystal.clusterHamiltonian Matrix.IsHermitian
  rw [conjTranspose_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [conjTranspose_smul, (bond_isHermitian (h e) _).eq]
  simp

/-- A certificate for all basis states bounds the least eigenvalue of every cluster. -/
theorem xyz_clusters {x y z : Fin nb → ℚ} {E : List IntEdge} (hE : XyzMatch K x y z E)
    (hlt : ∀ e ∈ E, (e.t < m ∧ e.h < m) ∧ e.t ≠ e.h) {P : Params} {cols : List ℕ} {e₀ : ℕ}
    (hS : 0 < P.S) (hn : 2 ^ m ≤ 2 ^ P.d)
    (hP : sizeCheck P cols.length = true ∧ colsCheck P cols = true)
    (h : ∀ i < 2 ^ m, rowCheck P cols (spinRow id id E e₀ i) i = true) (c : Fin nc) :
    -(e₀ : ℝ) / 40000
      ≤ minEigenvalue (K.clusterHamiltonian (fun b => xyzCoupling (x b) (y b) (z b)) c) := by
  obtain ⟨h1, h2⟩ := hE c
  refine le_minEigenvalue (clusterHamiltonian_isHermitian fun e => (h1 e).1) ?_
    (fun e he => (hlt e he).1) (fun e he => (hlt e he).2) hS hn hP.1 hP.2 h
  exact (represents_xyz (w := fun e => K.weight c e) (fun e => (h1 e).1) (fun e => (h1 e).2.1)
    (fun e => (h1 e).2.2.1) fun e => (h1 e).2.2.2).of_perm h2

/-- A certificate for the central sector bounds the least eigenvalue of a cluster with Heisenberg
couplings. -/
theorem heisenberg_clusters {n : ℕ} (hs : statesCheck m (m / 2) n = true)
    (hr : ranksCheck m (m / 2) n (2 ^ m) = true) {j : Fin nb → ℚ} {E : List IntEdge}
    (hE : ∀ c, (∀ e, K.tail c e ≠ K.head c e
      ∧ (toNatural (20000 * K.weight c e * j (K.kind c e)) : ℚ)
        = 20000 * K.weight c e * j (K.kind c e)
      ∧ (toNatural (10000 * K.weight c e * j (K.kind c e)) : ℚ)
        = 10000 * K.weight c e * j (K.kind c e))
      ∧ E = List.ofFn fun e => IntEdge.mk (K.tail c e) (K.head c e) 0
        (toNatural (20000 * K.weight c e * j (K.kind c e)))
        (toNatural (10000 * K.weight c e * j (K.kind c e))))
    {P : Params} {cols : List ℕ} {e₀ : ℕ} (hS : 0 < P.S) (hn : n ≤ 2 ^ P.d)
    (hP : sizeCheck P cols.length = true ∧ colsCheck P cols = true)
    (h : ∀ i < n, rowCheck P cols (spinRow (sectorState m) (sectorRank m) E e₀ i) i = true)
    (c : Fin nc) : -(e₀ : ℝ) / 40000
      ≤ minEigenvalue (K.clusterHamiltonian (fun b => xyzCoupling (j b) (j b) (j b)) c) := by
  obtain ⟨h1, h2⟩ := hE c
  rw [h2] at h
  exact heisenberg_cluster_bound (w := fun e => K.weight c e) (j := fun e => j (K.kind c e)) hs hr
    (fun e => (h1 e).1) (fun e => (h1 e).2.1) (fun e => (h1 e).2.2) hS hn hP.1 hP.2 h

/-- A certificate bounds the least eigenvalue of a cluster with Dzyaloshinskii--Moriya couplings. -/
theorem dm_cluster {D : ℚ} {c : Fin nc} {E : List IntEdge}
    (hE : (∀ e, K.tail c e ≠ K.head c e
      ∧ (toNatural (20000 * K.weight c e * D) : ℚ) = 20000 * K.weight c e * D
      ∧ (toNatural (20000 * K.weight c e) : ℚ) = 20000 * K.weight c e
      ∧ (toNatural (10000 * K.weight c e) : ℚ) = 10000 * K.weight c e)
      ∧ E = List.ofFn fun e => IntEdge.mk (K.tail c e) (K.head c e)
        (toNatural (20000 * K.weight c e * D)) (toNatural (20000 * K.weight c e))
        (toNatural (10000 * K.weight c e)))
    {P : Params} {cols : List ℕ} {e₀ : ℕ} (hS : 0 < P.S) (hn : 2 ^ (m + 1) ≤ 2 ^ P.d)
    (hP : sizeCheck P cols.length = true ∧ colsCheck P cols = true)
    (h : ∀ i < 2 ^ (m + 1), rowCheck P cols (dmRow m E e₀ i) i = true) :
    -(e₀ : ℝ) / 40000 ≤ minEigenvalue (K.clusterHamiltonian (fun _ => dmCoupling D) c) := by
  obtain ⟨h1, h2⟩ := hE
  rw [h2] at h
  exact dm_cluster_bound (w := fun e => K.weight c e) (D := fun _ => D) (fun e => (h1 e).1)
    (fun e => (h1 e).2.1) (fun e => (h1 e).2.2.1) (fun e => (h1 e).2.2.2) hS hn hP.1 hP.2 h

end Crystal

end SignFloor.Certificate
