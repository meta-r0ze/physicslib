import Mathlib.Data.Rat.Defs
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic

/-!
# Exact `3×3×3` lattice Green function

The first volume-persistent cube (`3×3×3`, one interior vertex, `MinimalCube.cube_interior_iff`)
has a rational Dirichlet Green function with small denominators: the substrate Laplacian's
inverse on the cube, the static kernel behind `CoulombKernel`.

* `greenCube3`, `cube3Lap`: the Green rows and the Dirichlet Laplacian on the 27 sites.
* `cube3Lap_green`: `L G(·, j) = δ_j` for every site `j`.
* `greenCube3_symm`: `G` is symmetric.

Moved from `PMAtoms.LatticeCharge3` (Nov 2026); the nuclear charge-energy consequences stay
there.
-/

namespace E8Action.LatticeGreen

/-- Exact `3×3×3` Green rows. -/
def green3Rows : List (List Rat) :=
[
  [(353)/(1904), (107)/(2856), (15)/(1904), (107)/(2856), (15)/(952), (1)/(204), (15)/(1904), (1)/(204), (11)/(5712), (107)/(2856), (15)/(952), (1)/(204), (15)/(952), (1)/(102), (11)/(2856), (1)/(204), (11)/(2856), (5)/(2856), (15)/(1904), (1)/(204), (11)/(5712), (1)/(204), (11)/(2856), (5)/(2856), (11)/(5712), (5)/(2856), (5)/(5712)],
  [(107)/(2856), (23)/(119), (107)/(2856), (15)/(952), (121)/(2856), (15)/(952), (1)/(204), (1)/(102), (1)/(204), (15)/(952), (121)/(2856), (15)/(952), (1)/(102), (1)/(51), (1)/(102), (11)/(2856), (19)/(2856), (11)/(2856), (1)/(204), (1)/(102), (1)/(204), (11)/(2856), (19)/(2856), (11)/(2856), (5)/(2856), (1)/(357), (5)/(2856)],
  [(15)/(1904), (107)/(2856), (353)/(1904), (1)/(204), (15)/(952), (107)/(2856), (11)/(5712), (1)/(204), (15)/(1904), (1)/(204), (15)/(952), (107)/(2856), (11)/(2856), (1)/(102), (15)/(952), (5)/(2856), (11)/(2856), (1)/(204), (11)/(5712), (1)/(204), (15)/(1904), (5)/(2856), (11)/(2856), (1)/(204), (5)/(5712), (5)/(2856), (11)/(5712)],
  [(107)/(2856), (15)/(952), (1)/(204), (23)/(119), (121)/(2856), (1)/(102), (107)/(2856), (15)/(952), (1)/(204), (15)/(952), (1)/(102), (11)/(2856), (121)/(2856), (1)/(51), (19)/(2856), (15)/(952), (1)/(102), (11)/(2856), (1)/(204), (11)/(2856), (5)/(2856), (1)/(102), (19)/(2856), (1)/(357), (1)/(204), (11)/(2856), (5)/(2856)],
  [(15)/(952), (121)/(2856), (15)/(952), (121)/(2856), (145)/(714), (121)/(2856), (15)/(952), (121)/(2856), (15)/(952), (1)/(102), (1)/(51), (1)/(102), (1)/(51), (5)/(102), (1)/(51), (1)/(102), (1)/(51), (1)/(102), (11)/(2856), (19)/(2856), (11)/(2856), (19)/(2856), (3)/(238), (19)/(2856), (11)/(2856), (19)/(2856), (11)/(2856)],
  [(1)/(204), (15)/(952), (107)/(2856), (1)/(102), (121)/(2856), (23)/(119), (1)/(204), (15)/(952), (107)/(2856), (11)/(2856), (1)/(102), (15)/(952), (19)/(2856), (1)/(51), (121)/(2856), (11)/(2856), (1)/(102), (15)/(952), (5)/(2856), (11)/(2856), (1)/(204), (1)/(357), (19)/(2856), (1)/(102), (5)/(2856), (11)/(2856), (1)/(204)],
  [(15)/(1904), (1)/(204), (11)/(5712), (107)/(2856), (15)/(952), (1)/(204), (353)/(1904), (107)/(2856), (15)/(1904), (1)/(204), (11)/(2856), (5)/(2856), (15)/(952), (1)/(102), (11)/(2856), (107)/(2856), (15)/(952), (1)/(204), (11)/(5712), (5)/(2856), (5)/(5712), (1)/(204), (11)/(2856), (5)/(2856), (15)/(1904), (1)/(204), (11)/(5712)],
  [(1)/(204), (1)/(102), (1)/(204), (15)/(952), (121)/(2856), (15)/(952), (107)/(2856), (23)/(119), (107)/(2856), (11)/(2856), (19)/(2856), (11)/(2856), (1)/(102), (1)/(51), (1)/(102), (15)/(952), (121)/(2856), (15)/(952), (5)/(2856), (1)/(357), (5)/(2856), (11)/(2856), (19)/(2856), (11)/(2856), (1)/(204), (1)/(102), (1)/(204)],
  [(11)/(5712), (1)/(204), (15)/(1904), (1)/(204), (15)/(952), (107)/(2856), (15)/(1904), (107)/(2856), (353)/(1904), (5)/(2856), (11)/(2856), (1)/(204), (11)/(2856), (1)/(102), (15)/(952), (1)/(204), (15)/(952), (107)/(2856), (5)/(5712), (5)/(2856), (11)/(5712), (5)/(2856), (11)/(2856), (1)/(204), (11)/(5712), (1)/(204), (15)/(1904)],
  [(107)/(2856), (15)/(952), (1)/(204), (15)/(952), (1)/(102), (11)/(2856), (1)/(204), (11)/(2856), (5)/(2856), (23)/(119), (121)/(2856), (1)/(102), (121)/(2856), (1)/(51), (19)/(2856), (1)/(102), (19)/(2856), (1)/(357), (107)/(2856), (15)/(952), (1)/(204), (15)/(952), (1)/(102), (11)/(2856), (1)/(204), (11)/(2856), (5)/(2856)],
  [(15)/(952), (121)/(2856), (15)/(952), (1)/(102), (1)/(51), (1)/(102), (11)/(2856), (19)/(2856), (11)/(2856), (121)/(2856), (145)/(714), (121)/(2856), (1)/(51), (5)/(102), (1)/(51), (19)/(2856), (3)/(238), (19)/(2856), (15)/(952), (121)/(2856), (15)/(952), (1)/(102), (1)/(51), (1)/(102), (11)/(2856), (19)/(2856), (11)/(2856)],
  [(1)/(204), (15)/(952), (107)/(2856), (11)/(2856), (1)/(102), (15)/(952), (5)/(2856), (11)/(2856), (1)/(204), (1)/(102), (121)/(2856), (23)/(119), (19)/(2856), (1)/(51), (121)/(2856), (1)/(357), (19)/(2856), (1)/(102), (1)/(204), (15)/(952), (107)/(2856), (11)/(2856), (1)/(102), (15)/(952), (5)/(2856), (11)/(2856), (1)/(204)],
  [(15)/(952), (1)/(102), (11)/(2856), (121)/(2856), (1)/(51), (19)/(2856), (15)/(952), (1)/(102), (11)/(2856), (121)/(2856), (1)/(51), (19)/(2856), (145)/(714), (5)/(102), (3)/(238), (121)/(2856), (1)/(51), (19)/(2856), (15)/(952), (1)/(102), (11)/(2856), (121)/(2856), (1)/(51), (19)/(2856), (15)/(952), (1)/(102), (11)/(2856)],
  [(1)/(102), (1)/(51), (1)/(102), (1)/(51), (5)/(102), (1)/(51), (1)/(102), (1)/(51), (1)/(102), (1)/(51), (5)/(102), (1)/(51), (5)/(102), (11)/(51), (5)/(102), (1)/(51), (5)/(102), (1)/(51), (1)/(102), (1)/(51), (1)/(102), (1)/(51), (5)/(102), (1)/(51), (1)/(102), (1)/(51), (1)/(102)],
  [(11)/(2856), (1)/(102), (15)/(952), (19)/(2856), (1)/(51), (121)/(2856), (11)/(2856), (1)/(102), (15)/(952), (19)/(2856), (1)/(51), (121)/(2856), (3)/(238), (5)/(102), (145)/(714), (19)/(2856), (1)/(51), (121)/(2856), (11)/(2856), (1)/(102), (15)/(952), (19)/(2856), (1)/(51), (121)/(2856), (11)/(2856), (1)/(102), (15)/(952)],
  [(1)/(204), (11)/(2856), (5)/(2856), (15)/(952), (1)/(102), (11)/(2856), (107)/(2856), (15)/(952), (1)/(204), (1)/(102), (19)/(2856), (1)/(357), (121)/(2856), (1)/(51), (19)/(2856), (23)/(119), (121)/(2856), (1)/(102), (1)/(204), (11)/(2856), (5)/(2856), (15)/(952), (1)/(102), (11)/(2856), (107)/(2856), (15)/(952), (1)/(204)],
  [(11)/(2856), (19)/(2856), (11)/(2856), (1)/(102), (1)/(51), (1)/(102), (15)/(952), (121)/(2856), (15)/(952), (19)/(2856), (3)/(238), (19)/(2856), (1)/(51), (5)/(102), (1)/(51), (121)/(2856), (145)/(714), (121)/(2856), (11)/(2856), (19)/(2856), (11)/(2856), (1)/(102), (1)/(51), (1)/(102), (15)/(952), (121)/(2856), (15)/(952)],
  [(5)/(2856), (11)/(2856), (1)/(204), (11)/(2856), (1)/(102), (15)/(952), (1)/(204), (15)/(952), (107)/(2856), (1)/(357), (19)/(2856), (1)/(102), (19)/(2856), (1)/(51), (121)/(2856), (1)/(102), (121)/(2856), (23)/(119), (5)/(2856), (11)/(2856), (1)/(204), (11)/(2856), (1)/(102), (15)/(952), (1)/(204), (15)/(952), (107)/(2856)],
  [(15)/(1904), (1)/(204), (11)/(5712), (1)/(204), (11)/(2856), (5)/(2856), (11)/(5712), (5)/(2856), (5)/(5712), (107)/(2856), (15)/(952), (1)/(204), (15)/(952), (1)/(102), (11)/(2856), (1)/(204), (11)/(2856), (5)/(2856), (353)/(1904), (107)/(2856), (15)/(1904), (107)/(2856), (15)/(952), (1)/(204), (15)/(1904), (1)/(204), (11)/(5712)],
  [(1)/(204), (1)/(102), (1)/(204), (11)/(2856), (19)/(2856), (11)/(2856), (5)/(2856), (1)/(357), (5)/(2856), (15)/(952), (121)/(2856), (15)/(952), (1)/(102), (1)/(51), (1)/(102), (11)/(2856), (19)/(2856), (11)/(2856), (107)/(2856), (23)/(119), (107)/(2856), (15)/(952), (121)/(2856), (15)/(952), (1)/(204), (1)/(102), (1)/(204)],
  [(11)/(5712), (1)/(204), (15)/(1904), (5)/(2856), (11)/(2856), (1)/(204), (5)/(5712), (5)/(2856), (11)/(5712), (1)/(204), (15)/(952), (107)/(2856), (11)/(2856), (1)/(102), (15)/(952), (5)/(2856), (11)/(2856), (1)/(204), (15)/(1904), (107)/(2856), (353)/(1904), (1)/(204), (15)/(952), (107)/(2856), (11)/(5712), (1)/(204), (15)/(1904)],
  [(1)/(204), (11)/(2856), (5)/(2856), (1)/(102), (19)/(2856), (1)/(357), (1)/(204), (11)/(2856), (5)/(2856), (15)/(952), (1)/(102), (11)/(2856), (121)/(2856), (1)/(51), (19)/(2856), (15)/(952), (1)/(102), (11)/(2856), (107)/(2856), (15)/(952), (1)/(204), (23)/(119), (121)/(2856), (1)/(102), (107)/(2856), (15)/(952), (1)/(204)],
  [(11)/(2856), (19)/(2856), (11)/(2856), (19)/(2856), (3)/(238), (19)/(2856), (11)/(2856), (19)/(2856), (11)/(2856), (1)/(102), (1)/(51), (1)/(102), (1)/(51), (5)/(102), (1)/(51), (1)/(102), (1)/(51), (1)/(102), (15)/(952), (121)/(2856), (15)/(952), (121)/(2856), (145)/(714), (121)/(2856), (15)/(952), (121)/(2856), (15)/(952)],
  [(5)/(2856), (11)/(2856), (1)/(204), (1)/(357), (19)/(2856), (1)/(102), (5)/(2856), (11)/(2856), (1)/(204), (11)/(2856), (1)/(102), (15)/(952), (19)/(2856), (1)/(51), (121)/(2856), (11)/(2856), (1)/(102), (15)/(952), (1)/(204), (15)/(952), (107)/(2856), (1)/(102), (121)/(2856), (23)/(119), (1)/(204), (15)/(952), (107)/(2856)],
  [(11)/(5712), (5)/(2856), (5)/(5712), (1)/(204), (11)/(2856), (5)/(2856), (15)/(1904), (1)/(204), (11)/(5712), (1)/(204), (11)/(2856), (5)/(2856), (15)/(952), (1)/(102), (11)/(2856), (107)/(2856), (15)/(952), (1)/(204), (15)/(1904), (1)/(204), (11)/(5712), (107)/(2856), (15)/(952), (1)/(204), (353)/(1904), (107)/(2856), (15)/(1904)],
  [(5)/(2856), (1)/(357), (5)/(2856), (11)/(2856), (19)/(2856), (11)/(2856), (1)/(204), (1)/(102), (1)/(204), (11)/(2856), (19)/(2856), (11)/(2856), (1)/(102), (1)/(51), (1)/(102), (15)/(952), (121)/(2856), (15)/(952), (1)/(204), (1)/(102), (1)/(204), (15)/(952), (121)/(2856), (15)/(952), (107)/(2856), (23)/(119), (107)/(2856)],
  [(5)/(5712), (5)/(2856), (11)/(5712), (5)/(2856), (11)/(2856), (1)/(204), (11)/(5712), (1)/(204), (15)/(1904), (5)/(2856), (11)/(2856), (1)/(204), (11)/(2856), (1)/(102), (15)/(952), (1)/(204), (15)/(952), (107)/(2856), (11)/(5712), (1)/(204), (15)/(1904), (1)/(204), (15)/(952), (107)/(2856), (15)/(1904), (107)/(2856), (353)/(1904)]
]

def greenCube3 (i j : Fin 27) : Rat :=
  (green3Rows.getD i.val []).getD j.val 0

/-- Exact `3×3×3` adjacency. -/
def adj3Rows : List (List Bool) :=
[
  [false, true, false, true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  [true, false, true, false, true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  [false, true, false, false, false, true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  [true, false, false, false, true, false, true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  [false, true, false, true, false, true, false, true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false],
  [false, false, true, false, true, false, false, false, true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, true, false, false, false, true, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, true, false, true, false, true, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, true, false, true, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false],
  [true, false, false, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, true, false, false, false, false, false, false, false, false],
  [false, true, false, false, false, false, false, false, false, true, false, true, false, true, false, false, false, false, false, true, false, false, false, false, false, false, false],
  [false, false, true, false, false, false, false, false, false, false, true, false, false, false, true, false, false, false, false, false, true, false, false, false, false, false, false],
  [false, false, false, true, false, false, false, false, false, true, false, false, false, true, false, true, false, false, false, false, false, true, false, false, false, false, false],
  [false, false, false, false, true, false, false, false, false, false, true, false, true, false, true, false, true, false, false, false, false, false, true, false, false, false, false],
  [false, false, false, false, false, true, false, false, false, false, false, true, false, true, false, false, false, true, false, false, false, false, false, true, false, false, false],
  [false, false, false, false, false, false, true, false, false, false, false, false, true, false, false, false, true, false, false, false, false, false, false, false, true, false, false],
  [false, false, false, false, false, false, false, true, false, false, false, false, false, true, false, true, false, true, false, false, false, false, false, false, false, true, false],
  [false, false, false, false, false, false, false, false, true, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false, false, false, true],
  [false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, true, false, true, false, true, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, true, false, false, false, true, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, true, false, false, false, true, false, true, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, true, false, true, false, true, false, true, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, true, false, true, false, false, false, true],
  [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, true, false, false, false, true, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, true, false, true, false, true],
  [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, true, false, true, false]
]

def cube3Adj (i j : Fin 27) : Bool :=
  (adj3Rows.getD i.val []).getD j.val false

/-- Dirichlet Laplacian on the `3×3×3` cube. -/
def cube3Lap (f : Fin 27 → Rat) (v : Fin 27) : Rat :=
  6 * f v
    - (if cube3Adj 0 v then f 0 else 0)
    - (if cube3Adj 1 v then f 1 else 0)
    - (if cube3Adj 2 v then f 2 else 0)
    - (if cube3Adj 3 v then f 3 else 0)
    - (if cube3Adj 4 v then f 4 else 0)
    - (if cube3Adj 5 v then f 5 else 0)
    - (if cube3Adj 6 v then f 6 else 0)
    - (if cube3Adj 7 v then f 7 else 0)
    - (if cube3Adj 8 v then f 8 else 0)
    - (if cube3Adj 9 v then f 9 else 0)
    - (if cube3Adj 10 v then f 10 else 0)
    - (if cube3Adj 11 v then f 11 else 0)
    - (if cube3Adj 12 v then f 12 else 0)
    - (if cube3Adj 13 v then f 13 else 0)
    - (if cube3Adj 14 v then f 14 else 0)
    - (if cube3Adj 15 v then f 15 else 0)
    - (if cube3Adj 16 v then f 16 else 0)
    - (if cube3Adj 17 v then f 17 else 0)
    - (if cube3Adj 18 v then f 18 else 0)
    - (if cube3Adj 19 v then f 19 else 0)
    - (if cube3Adj 20 v then f 20 else 0)
    - (if cube3Adj 21 v then f 21 else 0)
    - (if cube3Adj 22 v then f 22 else 0)
    - (if cube3Adj 23 v then f 23 else 0)
    - (if cube3Adj 24 v then f 24 else 0)
    - (if cube3Adj 25 v then f 25 else 0)
    - (if cube3Adj 26 v then f 26 else 0)

/-- `G` inverts the Dirichlet Laplacian at every site. -/
theorem cube3Lap_green (j : Fin 27) :
    cube3Lap (fun i => greenCube3 i j) = fun v => if v = j then 1 else 0 := by
  have h : ∀ j v, cube3Lap (fun i => greenCube3 i j) v = if v = j then 1 else 0 := by
    decide +kernel
  exact funext (h j)

/-- `G` is symmetric. -/
theorem greenCube3_symm : ∀ i j : Fin 27, greenCube3 i j = greenCube3 j i := by
  decide +kernel

end E8Action.LatticeGreen
