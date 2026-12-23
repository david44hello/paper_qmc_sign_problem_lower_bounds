/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SignFloor.Certificate.Clusters
public import SignFloor.Paper.Table1Lattice
public import SignFloor.Certificate.Data.KagomeHeisenberg
public import SignFloor.Certificate.Data.PyrochloreDM020
public import SignFloor.Certificate.Data.PyrochloreDM021
public import SignFloor.Certificate.Data.PyrochloreDM022
public import SignFloor.Certificate.Data.PyrochloreDM023
public import SignFloor.Certificate.Data.PyrochloreDM040
public import SignFloor.Certificate.Data.PyrochloreDM041
public import SignFloor.Certificate.Data.PyrochloreDM042
public import SignFloor.Certificate.Data.PyrochloreDM043
public import SignFloor.Certificate.Data.PyrochloreHeisenberg
public import SignFloor.Certificate.Data.PyrochloreXXZ08
public import SignFloor.Certificate.Data.PyrochloreXXZ12
public import SignFloor.Certificate.Data.PyrochloreXXZ15
public import SignFloor.Certificate.Data.PyrochloreXYZ
public import SignFloor.Certificate.Data.Square040
public import SignFloor.Certificate.Data.Square050
public import SignFloor.Certificate.Data.Square060
public import SignFloor.Certificate.Data.Square065
public import SignFloor.Certificate.Data.Square070
public import SignFloor.Certificate.Data.Square100
public import SignFloor.Certificate.Data.TriangularDM02
public import SignFloor.Certificate.Data.TriangularDM04
public import SignFloor.Certificate.Data.TriangularHeisenberg
public import SignFloor.Certificate.Data.TriangularXXZ08
public import SignFloor.Certificate.Data.TriangularXXZ12
public import SignFloor.Certificate.Data.TriangularXYZ

/-!
# Table 1: floors in the thermodynamic limit

Every row belongs to a lattice with couplings in units of `J` (or `J₁`) and a covering cluster. The
lattices are all periodic quotients of the infinite lattice that do not identify cells at distance
at most two, for example all tori with sides at least three.
-/

@[expose] public section

open Matrix Filter

namespace SignFloor

open Crystal Certificate

theorem tableRow_of_clusters {d ns nb nc m ne : ℕ} {K : Crystal d ns nb nc m ne}
    {J : Fin nb → Matrix (Fin 3) (Fin 3) ℝ} {e s f : ℝ} (hns : 0 < ns) (hK : K.IsCover)
    {b : Fin nc → ℝ} (hb : ∀ c, b c ≤ minEigenvalue (K.clusterHamiltonian J c))
    (h1 : (∑ c, b c) / ns = e) (h2 : (∑ k, sigmaMin (J k)) / ns = s) (h3 : f = e + 1 / 4 * s)
    (h4 : 0 < f) : TableRow K J e s f := by
  refine ⟨hK, h3, h4, ?_, fun G _ _ _ ρ hρ => ?_, fun G _ _ _ ρ hρ => ?_⟩
  · rw [← h1]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun c _ => hb c) (Nat.cast_nonneg _)
  · have h5 := crystal_floor hK hρ J hb
    rw [h1, h2, ← h3] at h5
    exact h5
  · have h5 := crystal_floor_limit hns hK ρ hρ J hb
    simp only [h1, h2, ← h3] at h5
    exact ⟨h5.1, fun β hβ => ⟨(h5.2 β hβ).1, (h5.2 β hβ).2 h4⟩⟩

/-- The lattices of the table include all tori with sides at least three. -/
theorem table_1_tori {d : ℕ} {L : Fin d → ℕ} (hL : ∀ i, 3 ≤ L i) : IsLarge (torusHom L) :=
  torusHom_isLarge hL

/-- **Table 1**, triangular lattice, Heisenberg model. -/
theorem table_1_triangularHeisenberg :
    TableRow (triangularStar (19 / 50) (3 / 25)) (fun _ => xyzCoupling 1 1 1) (-(3171 / 5000)) 3
      (579 / 5000) := by
  have h := xyz_clusters (K := triangularStar (19 / 50) (3 / 25)) (x := fun _ => 1)
      (y := fun _ => 1)
    (z := fun _ => 1) (E := triangularHeisenbergEdges) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (sizesFast_eq triangularHeisenberg_sizes)
        triangularHeisenberg_rows
  refine tableRow_of_clusters (by norm_num) (triangularStar_isCover (by norm_num)) h ?_ ?_
      (by norm_num)
    (by norm_num)
  · norm_num
  · simp only [sigmaMin_xyzCoupling_of_nonneg (show (0 : ℚ) ≤ 1 by norm_num)
      (show (0 : ℚ) ≤ 1 by norm_num) (show (0 : ℚ) ≤ 1 by norm_num)]
    norm_num [min_def]

/-- **Table 1**, triangular lattice, XXZ model with `Δ = 0.8`. -/
theorem table_1_triangularXXZ08 :
    TableRow (triangularStar (19 / 50) (3 / 25)) (fun _ => xyzCoupling 1 1 (4 / 5))
      (-(5927 / 10000)) (12 / 5) (73 / 10000) := by
  have h := xyz_clusters (K := triangularStar (19 / 50) (3 / 25)) (x := fun _ => 1)
      (y := fun _ => 1)
    (z := fun _ => 4 / 5) (E := triangularXXZ08Edges) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (sizesFast_eq triangularXXZ08_sizes)
        triangularXXZ08_rows
  refine tableRow_of_clusters (by norm_num) (triangularStar_isCover (by norm_num)) h ?_ ?_
      (by norm_num)
    (by norm_num)
  · norm_num
  · simp only [sigmaMin_xyzCoupling_of_nonneg (show (0 : ℚ) ≤ 1 by norm_num)
      (show (0 : ℚ) ≤ 1 by norm_num) (show (0 : ℚ) ≤ 4 / 5 by norm_num)]
    norm_num [min_def]

/-- **Table 1**, triangular lattice, XXZ model with `Δ = 1.2`. -/
theorem table_1_triangularXXZ12 :
    TableRow (triangularStar (19 / 50) (3 / 25)) (fun _ => xyzCoupling 1 1 (6 / 5))
      (-(6773 / 10000)) 3 (727 / 10000) := by
  have h := xyz_clusters (K := triangularStar (19 / 50) (3 / 25)) (x := fun _ => 1)
      (y := fun _ => 1)
    (z := fun _ => 6 / 5) (E := triangularXXZ12Edges) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (sizesFast_eq triangularXXZ12_sizes)
        triangularXXZ12_rows
  refine tableRow_of_clusters (by norm_num) (triangularStar_isCover (by norm_num)) h ?_ ?_
      (by norm_num)
    (by norm_num)
  · norm_num
  · simp only [sigmaMin_xyzCoupling_of_nonneg (show (0 : ℚ) ≤ 1 by norm_num)
      (show (0 : ℚ) ≤ 1 by norm_num) (show (0 : ℚ) ≤ 6 / 5 by norm_num)]
    norm_num [min_def]

/-- **Table 1**, triangular lattice, XYZ model with couplings `1, 0.9, 0.8`. -/
theorem table_1_triangularXYZ :
    TableRow (triangularStar (19 / 50) (3 / 25)) (fun _ => xyzCoupling 1 (9 / 10) (4 / 5))
      (-(5713 / 10000)) (12 / 5) (287 / 10000) := by
  have h := xyz_clusters (K := triangularStar (19 / 50) (3 / 25)) (x := fun _ => 1)
      (y := fun _ => 9 / 10)
    (z := fun _ => 4 / 5) (E := triangularXYZEdges) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (sizesFast_eq triangularXYZ_sizes) triangularXYZ_rows
  refine tableRow_of_clusters (by norm_num) (triangularStar_isCover (by norm_num)) h ?_ ?_
      (by norm_num)
    (by norm_num)
  · norm_num
  · simp only [sigmaMin_xyzCoupling_of_nonneg (show (0 : ℚ) ≤ 1 by norm_num)
      (show (0 : ℚ) ≤ 9 / 10 by norm_num) (show (0 : ℚ) ≤ 4 / 5 by norm_num)]
    norm_num [min_def]

/-- **Table 1**, triangular lattice, Dzyaloshinskii--Moriya coupling `D = 0.2`. -/
theorem table_1_triangularDM02 :
    TableRow (triangularStar (19 / 50) (3 / 25)) (fun _ => dmCoupling (1 / 5)) (-(3377 / 5000)) 3
      (373 / 5000) := by
  have h0 := dm_cluster (K := triangularStar (19 / 50) (3 / 25)) (D := 1 / 5) (c := 0)
    (E := triangularDM02Edges) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (sizesFast_eq triangularDM02_sizes) triangularDM02_rows
  refine tableRow_of_clusters (b := fun _ => -(3377 / 5000)) (by norm_num)
      (triangularStar_isCover (by norm_num))
    (fun c => ?_) ?_ ?_ (by norm_num) (by norm_num)
  · fin_cases c
    · exact le_trans (by norm_num) h0
  · norm_num
  · simp only [sigmaMin_dmCoupling]
    norm_num

/-- **Table 1**, triangular lattice, Dzyaloshinskii--Moriya coupling `D = 0.4`. -/
theorem table_1_triangularDM04 :
    TableRow (triangularStar (37 / 100) (13 / 100)) (fun _ => dmCoupling (2 / 5)) (-(463 / 625)) 3
      (23 / 2500) := by
  have h0 := dm_cluster (K := triangularStar (37 / 100) (13 / 100)) (D := 2 / 5) (c := 0)
    (E := triangularDM04Edges) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (sizesFast_eq triangularDM04_sizes) triangularDM04_rows
  refine tableRow_of_clusters (b := fun _ => -(463 / 625)) (by norm_num)
      (triangularStar_isCover (by norm_num))
    (fun c => ?_) ?_ ?_ (by norm_num) (by norm_num)
  · fin_cases c
    · exact le_trans (by norm_num) h0
  · norm_num
  · simp only [sigmaMin_dmCoupling]
    norm_num

/-- **Table 1**, pyrochlore lattice, Heisenberg model. -/
theorem table_1_pyrochloreHeisenberg :
    TableRow (pyrochlorePair (37 / 100) (13 / 100)) (fun _ => xyzCoupling 1 1 1) (-(5651 / 10000))
      3 (1849 / 10000) := by
  have h := xyz_clusters (K := pyrochlorePair (37 / 100) (13 / 100)) (x := fun _ => 1)
      (y := fun _ => 1)
    (z := fun _ => 1) (E := pyrochloreHeisenbergEdges) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (sizesFast_eq pyrochloreHeisenberg_sizes)
        pyrochloreHeisenberg_rows
  refine tableRow_of_clusters (by norm_num) (pyrochlorePair_isCover (by norm_num)) h ?_ ?_
      (by norm_num)
    (by norm_num)
  · norm_num
  · simp only [sigmaMin_xyzCoupling_of_nonneg (show (0 : ℚ) ≤ 1 by norm_num)
      (show (0 : ℚ) ≤ 1 by norm_num) (show (0 : ℚ) ≤ 1 by norm_num)]
    norm_num [min_def]

/-- **Table 1**, pyrochlore lattice, XXZ model with `Δ = 0.8`. -/
theorem table_1_pyrochloreXXZ08 :
    TableRow (pyrochlorePair (37 / 100) (13 / 100)) (fun _ => xyzCoupling 1 1 (4 / 5))
      (-(5279 / 10000)) (12 / 5) (721 / 10000) := by
  have h := xyz_clusters (K := pyrochlorePair (37 / 100) (13 / 100)) (x := fun _ => 1)
      (y := fun _ => 1)
    (z := fun _ => 4 / 5) (E := pyrochloreXXZ08Edges) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (sizesFast_eq pyrochloreXXZ08_sizes)
        pyrochloreXXZ08_rows
  refine tableRow_of_clusters (by norm_num) (pyrochlorePair_isCover (by norm_num)) h ?_ ?_
      (by norm_num)
    (by norm_num)
  · norm_num
  · simp only [sigmaMin_xyzCoupling_of_nonneg (show (0 : ℚ) ≤ 1 by norm_num)
      (show (0 : ℚ) ≤ 1 by norm_num) (show (0 : ℚ) ≤ 4 / 5 by norm_num)]
    norm_num [min_def]

/-- **Table 1**, pyrochlore lattice, XXZ model with `Δ = 1.2`. -/
theorem table_1_pyrochloreXXZ12 :
    TableRow (pyrochlorePair (37 / 100) (13 / 100)) (fun _ => xyzCoupling 1 1 (6 / 5))
      (-(6033 / 10000)) 3 (1467 / 10000) := by
  have h := xyz_clusters (K := pyrochlorePair (37 / 100) (13 / 100)) (x := fun _ => 1)
      (y := fun _ => 1)
    (z := fun _ => 6 / 5) (E := pyrochloreXXZ12Edges) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (sizesFast_eq pyrochloreXXZ12_sizes)
        pyrochloreXXZ12_rows
  refine tableRow_of_clusters (by norm_num) (pyrochlorePair_isCover (by norm_num)) h ?_ ?_
      (by norm_num)
    (by norm_num)
  · norm_num
  · simp only [sigmaMin_xyzCoupling_of_nonneg (show (0 : ℚ) ≤ 1 by norm_num)
      (show (0 : ℚ) ≤ 1 by norm_num) (show (0 : ℚ) ≤ 6 / 5 by norm_num)]
    norm_num [min_def]

/-- **Table 1**, pyrochlore lattice, XXZ model with `Δ = 1.5`. -/
theorem table_1_pyrochloreXXZ15 :
    TableRow (pyrochlorePair (9 / 25) (7 / 50)) (fun _ => xyzCoupling 1 1 (3 / 2)) (-(3341 / 5000))
      3 (409 / 5000) := by
  have h := xyz_clusters (K := pyrochlorePair (9 / 25) (7 / 50)) (x := fun _ => 1) (y := fun _ => 1)
    (z := fun _ => 3 / 2) (E := pyrochloreXXZ15Edges) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (sizesFast_eq pyrochloreXXZ15_sizes)
        pyrochloreXXZ15_rows
  refine tableRow_of_clusters (by norm_num) (pyrochlorePair_isCover (by norm_num)) h ?_ ?_
      (by norm_num)
    (by norm_num)
  · norm_num
  · simp only [sigmaMin_xyzCoupling_of_nonneg (show (0 : ℚ) ≤ 1 by norm_num)
      (show (0 : ℚ) ≤ 1 by norm_num) (show (0 : ℚ) ≤ 3 / 2 by norm_num)]
    norm_num [min_def]

/-- **Table 1**, pyrochlore lattice, XYZ model with couplings `1, 0.9, 0.8`. -/
theorem table_1_pyrochloreXYZ :
    TableRow (pyrochlorePair (37 / 100) (13 / 100)) (fun _ => xyzCoupling 1 (9 / 10) (4 / 5))
      (-(509 / 1000)) (12 / 5) (91 / 1000) := by
  have h := xyz_clusters (K := pyrochlorePair (37 / 100) (13 / 100)) (x := fun _ => 1)
      (y := fun _ => 9 / 10)
    (z := fun _ => 4 / 5) (E := pyrochloreXYZEdges) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (sizesFast_eq pyrochloreXYZ_sizes) pyrochloreXYZ_rows
  refine tableRow_of_clusters (by norm_num) (pyrochlorePair_isCover (by norm_num)) h ?_ ?_
      (by norm_num)
    (by norm_num)
  · norm_num
  · simp only [sigmaMin_xyzCoupling_of_nonneg (show (0 : ℚ) ≤ 1 by norm_num)
      (show (0 : ℚ) ≤ 9 / 10 by norm_num) (show (0 : ℚ) ≤ 4 / 5 by norm_num)]
    norm_num [min_def]

/-- **Table 1**, pyrochlore lattice, Dzyaloshinskii--Moriya coupling `D = 0.2`. -/
theorem table_1_pyrochloreDM02 :
    TableRow (pyrochlorePair (9 / 25) (7 / 50)) (fun _ => dmCoupling (1 / 5)) (-(3007 / 5000)) 3
      (743 / 5000) := by
  have h0 := dm_cluster (K := pyrochlorePair (9 / 25) (7 / 50)) (D := 1 / 5) (c := 0)
    (E := pyrochloreDM020Edges) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (sizesFast_eq pyrochloreDM020_sizes) pyrochloreDM020_rows
  have h1 := dm_cluster (K := pyrochlorePair (9 / 25) (7 / 50)) (D := 1 / 5) (c := 1)
    (E := pyrochloreDM021Edges) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (sizesFast_eq pyrochloreDM021_sizes) pyrochloreDM021_rows
  have h2 := dm_cluster (K := pyrochlorePair (9 / 25) (7 / 50)) (D := 1 / 5) (c := 2)
    (E := pyrochloreDM022Edges) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (sizesFast_eq pyrochloreDM022_sizes) pyrochloreDM022_rows
  have h3 := dm_cluster (K := pyrochlorePair (9 / 25) (7 / 50)) (D := 1 / 5) (c := 3)
    (E := pyrochloreDM023Edges) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (sizesFast_eq pyrochloreDM023_sizes) pyrochloreDM023_rows
  refine tableRow_of_clusters (b := fun _ => -(3007 / 5000)) (by norm_num)
      (pyrochlorePair_isCover (by norm_num))
    (fun c => ?_) ?_ ?_ (by norm_num) (by norm_num)
  · fin_cases c
    · exact le_trans (by norm_num) h0
    · exact le_trans (by norm_num) h1
    · exact le_trans (by norm_num) h2
    · exact le_trans (by norm_num) h3
  · norm_num
  · simp only [sigmaMin_dmCoupling]
    norm_num

/-- **Table 1**, pyrochlore lattice, Dzyaloshinskii--Moriya coupling `D = 0.4`. -/
theorem table_1_pyrochloreDM04 :
    TableRow (pyrochlorePair (7 / 20) (3 / 20)) (fun _ => dmCoupling (2 / 5)) (-(3303 / 5000)) 3
      (447 / 5000) := by
  have h0 := dm_cluster (K := pyrochlorePair (7 / 20) (3 / 20)) (D := 2 / 5) (c := 0)
    (E := pyrochloreDM040Edges) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (sizesFast_eq pyrochloreDM040_sizes) pyrochloreDM040_rows
  have h1 := dm_cluster (K := pyrochlorePair (7 / 20) (3 / 20)) (D := 2 / 5) (c := 1)
    (E := pyrochloreDM041Edges) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (sizesFast_eq pyrochloreDM041_sizes) pyrochloreDM041_rows
  have h2 := dm_cluster (K := pyrochlorePair (7 / 20) (3 / 20)) (D := 2 / 5) (c := 2)
    (E := pyrochloreDM042Edges) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (sizesFast_eq pyrochloreDM042_sizes) pyrochloreDM042_rows
  have h3 := dm_cluster (K := pyrochlorePair (7 / 20) (3 / 20)) (D := 2 / 5) (c := 3)
    (E := pyrochloreDM043Edges) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (sizesFast_eq pyrochloreDM043_sizes) pyrochloreDM043_rows
  refine tableRow_of_clusters (b := fun _ => -(3303 / 5000)) (by norm_num)
      (pyrochlorePair_isCover (by norm_num))
    (fun c => ?_) ?_ ?_ (by norm_num) (by norm_num)
  · fin_cases c
    · exact le_trans (by norm_num) h0
    · exact le_trans (by norm_num) h1
    · exact le_trans (by norm_num) h2
    · exact le_trans (by norm_num) h3
  · norm_num
  · simp only [sigmaMin_dmCoupling]
    norm_num

/-- **Table 1**, the `J₁`--`J₂` model on the square lattice with `J₂ / J₁ = 2 / 5`. -/
theorem table_1_square040 :
    TableRow (squareBlock (2 / 5) (1 / 20) (1 / 4) (1 / 4))
      (fun b => xyzCoupling (![1, 1, 2 / 5, 2 / 5] b) (![1, 1, 2 / 5, 2 / 5] b)
          (![1, 1, 2 / 5, 2 / 5] b))
      (-(2857 / 5000)) (14 / 5) (643 / 5000) := by
  have h := heisenberg_clusters (K := squareBlock (2 / 5) (1 / 20) (1 / 4) (1 / 4)) states9_check
      ranks9_check
    (j := ![1, 1, 2 / 5, 2 / 5]) (E := square040Edges) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (sizesFast_eq square040_sizes) square040_rows
  refine tableRow_of_clusters (by norm_num) (squareBlock_isCover (by norm_num) (by norm_num)) h
    ?_ ?_ (by norm_num) (by norm_num)
  · norm_num
  · simp only [Fin.sum_univ_four]
    norm_num [sigmaMin_xyzCoupling]

/-- **Table 1**, the `J₁`--`J₂` model on the square lattice with `J₂ / J₁ = 1 / 2`. -/
theorem table_1_square050 :
    TableRow (squareBlock (17 / 50) (2 / 25) (1 / 4) (1 / 4))
      (fun b => xyzCoupling (![1, 1, 1 / 2, 1 / 2] b) (![1, 1, 1 / 2, 1 / 2] b)
          (![1, 1, 1 / 2, 1 / 2] b))
      (-(5563 / 10000)) 3 (1937 / 10000) := by
  have h := heisenberg_clusters (K := squareBlock (17 / 50) (2 / 25) (1 / 4) (1 / 4)) states9_check
      ranks9_check
    (j := ![1, 1, 1 / 2, 1 / 2]) (E := square050Edges) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (sizesFast_eq square050_sizes) square050_rows
  refine tableRow_of_clusters (by norm_num) (squareBlock_isCover (by norm_num) (by norm_num)) h
    ?_ ?_ (by norm_num) (by norm_num)
  · norm_num
  · simp only [Fin.sum_univ_four]
    norm_num [sigmaMin_xyzCoupling]

/-- **Table 1**, the `J₁`--`J₂` model on the square lattice with `J₂ / J₁ = 3 / 5`. -/
theorem table_1_square060 :
    TableRow (squareBlock (17 / 50) (2 / 25) (7 / 20) (3 / 20))
      (fun b => xyzCoupling (![1, 1, 3 / 5, 3 / 5] b) (![1, 1, 3 / 5, 3 / 5] b)
          (![1, 1, 3 / 5, 3 / 5] b))
      (-(5453 / 10000)) (16 / 5) (2547 / 10000) := by
  have h := heisenberg_clusters (K := squareBlock (17 / 50) (2 / 25) (7 / 20) (3 / 20))
      states9_check ranks9_check
    (j := ![1, 1, 3 / 5, 3 / 5]) (E := square060Edges) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (sizesFast_eq square060_sizes) square060_rows
  refine tableRow_of_clusters (by norm_num) (squareBlock_isCover (by norm_num) (by norm_num)) h
    ?_ ?_ (by norm_num) (by norm_num)
  · norm_num
  · simp only [Fin.sum_univ_four]
    norm_num [sigmaMin_xyzCoupling]

/-- **Table 1**, the `J₁`--`J₂` model on the square lattice with `J₂ / J₁ = 13 / 20`. -/
theorem table_1_square065 :
    TableRow (squareBlock (17 / 50) (2 / 25) (7 / 20) (3 / 20))
      (fun b => xyzCoupling (![1, 1, 13 / 20, 13 / 20] b) (![1, 1, 13 / 20, 13 / 20] b)
          (![1, 1, 13 / 20, 13 / 20] b))
      (-(5623 / 10000)) (33 / 10) (2627 / 10000) := by
  have h := heisenberg_clusters (K := squareBlock (17 / 50) (2 / 25) (7 / 20) (3 / 20))
      states9_check ranks9_check
    (j := ![1, 1, 13 / 20, 13 / 20]) (E := square065Edges) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (sizesFast_eq square065_sizes) square065_rows
  refine tableRow_of_clusters (by norm_num) (squareBlock_isCover (by norm_num) (by norm_num)) h
    ?_ ?_ (by norm_num) (by norm_num)
  · norm_num
  · simp only [Fin.sum_univ_four]
    norm_num [sigmaMin_xyzCoupling]

/-- **Table 1**, the `J₁`--`J₂` model on the square lattice with `J₂ / J₁ = 7 / 10`. -/
theorem table_1_square070 :
    TableRow (squareBlock (17 / 50) (2 / 25) (7 / 20) (3 / 20))
      (fun b => xyzCoupling (![1, 1, 7 / 10, 7 / 10] b) (![1, 1, 7 / 10, 7 / 10] b)
          (![1, 1, 7 / 10, 7 / 10] b))
      (-(2961 / 5000)) (17 / 5) (1289 / 5000) := by
  have h := heisenberg_clusters (K := squareBlock (17 / 50) (2 / 25) (7 / 20) (3 / 20))
      states9_check ranks9_check
    (j := ![1, 1, 7 / 10, 7 / 10]) (E := square070Edges) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (sizesFast_eq square070_sizes) square070_rows
  refine tableRow_of_clusters (by norm_num) (squareBlock_isCover (by norm_num) (by norm_num)) h
    ?_ ?_ (by norm_num) (by norm_num)
  · norm_num
  · simp only [Fin.sum_univ_four]
    norm_num [sigmaMin_xyzCoupling]

/-- **Table 1**, the `J₁`--`J₂` model on the square lattice with `J₂ / J₁ = 1`. -/
theorem table_1_square100 :
    TableRow (squareBlock (7 / 25) (11 / 100) (9 / 20) (1 / 20))
      (fun b => xyzCoupling (![1, 1, 1, 1] b) (![1, 1, 1, 1] b) (![1, 1, 1, 1] b)) (-(3981 / 5000))
      4 (1019 / 5000) := by
  have h := heisenberg_clusters (K := squareBlock (7 / 25) (11 / 100) (9 / 20) (1 / 20))
      states9_check ranks9_check
    (j := ![1, 1, 1, 1]) (E := square100Edges) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (sizesFast_eq square100_sizes) square100_rows
  refine tableRow_of_clusters (by norm_num) (squareBlock_isCover (by norm_num) (by norm_num)) h
    ?_ ?_ (by norm_num) (by norm_num)
  · norm_num
  · simp only [Fin.sum_univ_four]
    norm_num [sigmaMin_xyzCoupling]

/-- **Table 1**, kagome lattice, Heisenberg model. The cluster is the Star of David with twelve
sites, one for each cell of three sites. -/
theorem table_1_kagomeHeisenberg :
    TableRow (kagomeStar (2 / 5) (3 / 10)) (fun _ => xyzCoupling 1 1 1) (-(4729 / 10000)) 2
      (271 / 10000) := by
  have h := heisenberg_clusters (K := kagomeStar (2 / 5) (3 / 10)) states12_check ranks12_check
    (j := fun _ => 1) (E := kagomeHeisenbergEdges) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (sizesFast_eq kagomeHeisenberg_sizes) kagomeHeisenberg_rows
  refine tableRow_of_clusters (by norm_num) (kagomeStar_isCover (by norm_num)) h ?_ ?_
    (by norm_num) (by norm_num)
  · norm_num
  · simp only [sigmaMin_xyzCoupling_of_nonneg (show (0 : ℚ) ≤ 1 by norm_num)
      (show (0 : ℚ) ≤ 1 by norm_num) (show (0 : ℚ) ≤ 1 by norm_num)]
    norm_num

/-- The same row with its numbers written in another way. -/
theorem TableRow.cast {d ns nb nc m ne : ℕ} {K K' : Crystal d ns nb nc m ne}
    {J J' : Fin nb → Matrix (Fin 3) (Fin 3) ℝ} {e e' s s' f f' : ℝ} (h : TableRow K J e s f)
    (hK : K' = K) (hJ : J' = J) (he : e' = e) (hs : s' = s) (hf : f' = f) :
    TableRow K' J' e' s' f' := by
  subst hK hJ he hs hf
  exact h

theorem squareCoupling_eq (J₂ : ℚ) : squareCoupling J₂
    = fun b => xyzCoupling (![1, 1, J₂, J₂] b) (![1, 1, J₂, J₂] b) (![1, 1, J₂, J₂] b) := by
  funext b
  fin_cases b <;> rfl

/-- **Table 1**, all twenty rows with the printed numbers. The arguments of a row are the lattice
with the weights of its cluster, the couplings, the cluster bound `e`, the bond sum `s` and the
floor `f`, in units of `J` or `J₁`. The rows are the triangular lattice (Heisenberg, XXZ with
`Δ = 0.8` and `1.2`, XYZ, Dzyaloshinskii--Moriya with `D = 0.2` and `0.4`), the pyrochlore lattice
(Heisenberg, XXZ with `Δ = 0.8`, `1.2` and `1.5`, XYZ, Dzyaloshinskii--Moriya with `D = 0.2` and
`0.4`), the kagome lattice (Heisenberg) and the square lattice with `J₂ / J₁ = 0.4`, `0.5`, `0.6`,
`0.65`, `0.7`, `1`. -/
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
    TableRow (squareBlock 0.28 0.11 0.45 0.05) (squareCoupling 1) (-0.7962) 4 0.2038 :=
  ⟨table_1_triangularHeisenberg.cast (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num),
   table_1_triangularXXZ08.cast (by norm_num) (by norm_num) (by norm_num) (by norm_num)
       (by norm_num),
   table_1_triangularXXZ12.cast (by norm_num) (by norm_num) (by norm_num) (by norm_num)
       (by norm_num),
   table_1_triangularXYZ.cast (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
   table_1_triangularDM02.cast (by norm_num) (by norm_num) (by norm_num) (by norm_num)
       (by norm_num),
   table_1_triangularDM04.cast (by norm_num) (by norm_num) (by norm_num) (by norm_num)
       (by norm_num),
   table_1_pyrochloreHeisenberg.cast (by norm_num) (by norm_num) (by norm_num) (by norm_num)
       (by norm_num),
   table_1_pyrochloreXXZ08.cast (by norm_num) (by norm_num) (by norm_num) (by norm_num)
       (by norm_num),
   table_1_pyrochloreXXZ12.cast (by norm_num) (by norm_num) (by norm_num) (by norm_num)
       (by norm_num),
   table_1_pyrochloreXXZ15.cast (by norm_num) (by norm_num) (by norm_num) (by norm_num)
       (by norm_num),
   table_1_pyrochloreXYZ.cast (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
   table_1_pyrochloreDM02.cast (by norm_num) (by norm_num) (by norm_num) (by norm_num)
       (by norm_num),
   table_1_pyrochloreDM04.cast (by norm_num) (by norm_num) (by norm_num) (by norm_num)
       (by norm_num),
   table_1_kagomeHeisenberg.cast (by norm_num) (by norm_num) (by norm_num) (by norm_num)
       (by norm_num),
   table_1_square040.cast (by norm_num) ((squareCoupling_eq _).trans (by norm_num)) (by norm_num)
       (by norm_num)
    (by norm_num),
   table_1_square050.cast (by norm_num) ((squareCoupling_eq _).trans (by norm_num)) (by norm_num)
       (by norm_num)
    (by norm_num),
   table_1_square060.cast (by norm_num) ((squareCoupling_eq _).trans (by norm_num)) (by norm_num)
       (by norm_num)
    (by norm_num),
   table_1_square065.cast (by norm_num) ((squareCoupling_eq _).trans (by norm_num)) (by norm_num)
       (by norm_num)
    (by norm_num),
   table_1_square070.cast (by norm_num) ((squareCoupling_eq _).trans (by norm_num)) (by norm_num)
       (by norm_num)
    (by norm_num),
   table_1_square100.cast (by norm_num) ((squareCoupling_eq _).trans (by norm_num)) (by norm_num)
       (by norm_num)
    (by norm_num)⟩

/-- The inverse temperatures of the abstract, in units of `1 / J`: the floors at positive
temperature are positive for `β > 5.99` on the triangular lattice and for `β > 25.58` on the kagome
lattice. -/
theorem table_1_temperatures :
    Real.log 2 / (579 / 5000) < 5.99 ∧ Real.log 2 / (271 / 10000) < 25.58 := by
  have h := Real.log_two_lt_d9
  constructor <;> rw [div_lt_iff₀ (by norm_num)] <;> linarith

end SignFloor
