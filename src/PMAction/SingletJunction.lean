import Mathlib.Tactic

/-!
# The least length of a three-carrier flux junction

A colour singlet has three flux lines. Each line starts at one carrier.
The lines meet at one junction, the epsilon vertex `PMAction.ColourSinglet.eps3`.
Each link costs one fundamental flux price. On the cubic lattice, length is
L1 distance: add the absolute coordinate changes along the three axes.

The least total length is `spread`. On each axis it is the largest carrier
coordinate minus the smallest. A median coordinate attains this bound.
Choose that median on each axis to obtain a lattice junction. The total
counts each flux line, even when two lines share a lattice link.
This is the string-length term used by `tools/three_carrier_string.py`.
On the 3x3x3 cube, the string term in `tools/three_carrier_string_dirac.py`
lies between 0 and 6 links. It is zero exactly when all three carriers occupy
one site (`spread_eq_zero_iff`).
The link price, g^2 C_F / 2 at the derived coupling, is not in this file.
-/

namespace PMAction.SingletJunction

/-- Any junction on one axis costs at least the carrier-coordinate range. -/
theorem sum_abs_ge (a b c j : ℤ) :
    max a (max b c) - min a (min b c) ≤ |a - j| + |b - j| + |c - j| := by
  simp only [abs_eq_max_neg, max_def, min_def]
  split_ifs <;> omega

/-- The median coordinate attains the one-axis range bound. -/
theorem sum_abs_median (a b c : ℤ) :
    |a - (a + b + c - max a (max b c) - min a (min b c))| +
      |b - (a + b + c - max a (max b c) - min a (min b c))| +
      |c - (a + b + c - max a (max b c) - min a (min b c))| =
      max a (max b c) - min a (min b c) := by
  simp only [abs_eq_max_neg, max_def, min_def]
  split_ifs <;> omega

/-- Total L1 length: carrier i, axis k, common junction j. -/
def junctionLength (x : Fin 3 → Fin 3 → ℤ) (j : Fin 3 → ℤ) : ℤ :=
  ∑ i, ∑ k, |x i k - j k|

/-- Sum of the three axis ranges of the carrier coordinates. -/
def spread (x : Fin 3 → Fin 3 → ℤ) : ℤ :=
  ∑ k, (max (x 0 k) (max (x 1 k) (x 2 k)) -
    min (x 0 k) (min (x 1 k) (x 2 k)))

/-- The axis-range sum is a lower bound for every lattice junction. -/
theorem junction_least (x : Fin 3 → Fin 3 → ℤ) (j : Fin 3 → ℤ) :
    spread x ≤ junctionLength x j := by
  unfold spread junctionLength
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro k _
  simpa only [Fin.sum_univ_three] using sum_abs_ge (x 0 k) (x 1 k) (x 2 k) (j k)

/-- A median on each axis gives a lattice junction of exactly the least length. -/
theorem junction_attained (x : Fin 3 → Fin 3 → ℤ) :
    ∃ j, junctionLength x j = spread x := by
  refine ⟨fun k => x 0 k + x 1 k + x 2 k - max (x 0 k) (max (x 1 k) (x 2 k)) -
    min (x 0 k) (min (x 1 k) (x 2 k)), ?_⟩
  unfold junctionLength spread
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simpa only [Fin.sum_univ_three] using sum_abs_median (x 0 k) (x 1 k) (x 2 k)

/-- The sum of the axis ranges is nonnegative on the whole integer lattice. -/
theorem spread_nonneg (x : Fin 3 → Fin 3 → ℤ) : 0 ≤ spread x := by
  apply Finset.sum_nonneg
  intro k _
  exact sub_nonneg.mpr ((min_le_left _ _).trans (le_max_left _ _))

/-- Coordinates in 0..2 give at most two links per axis, hence six in total. -/
theorem spread_le_six (x : Fin 3 → Fin 3 → ℤ)
    (hx : ∀ i k, 0 ≤ x i k ∧ x i k ≤ 2) : spread x ≤ 6 := by
  have ha (k : Fin 3) :
      max (x 0 k) (max (x 1 k) (x 2 k)) -
        min (x 0 k) (min (x 1 k) (x 2 k)) ≤ 2 := by
    have h0 := hx 0 k
    have h1 := hx 1 k
    have h2 := hx 2 k
    simp only [max_def, min_def]
    split_ifs <;> omega
  calc
    spread x ≤ ∑ _k : Fin 3, (2 : ℤ) := Finset.sum_le_sum (fun k _ => ha k)
    _ = 6 := by norm_num

/-- Zero total length means that the three carriers occupy the same site. -/
theorem spread_eq_zero_iff (x : Fin 3 → Fin 3 → ℤ) :
    spread x = 0 ↔ x 0 = x 1 ∧ x 1 = x 2 := by
  constructor
  · intro hz
    have hn (k : Fin 3) : 0 ≤ max (x 0 k) (max (x 1 k) (x 2 k)) -
        min (x 0 k) (min (x 1 k) (x 2 k)) :=
      sub_nonneg.mpr ((min_le_left _ _).trans (le_max_left _ _))
    have he (k : Fin 3) : max (x 0 k) (max (x 1 k) (x 2 k)) -
        min (x 0 k) (min (x 1 k) (x 2 k)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).mp hz k (Finset.mem_univ k)
    have hcoords (k : Fin 3) : x 0 k = x 1 k ∧ x 1 k = x 2 k := by
      have h := he k
      simp only [max_def, min_def] at h
      split_ifs at h <;> constructor <;> omega
    exact ⟨funext (fun k => (hcoords k).1), funext (fun k => (hcoords k).2)⟩
  · rintro ⟨h01, h12⟩
    simp [spread, h01, h12]

end PMAction.SingletJunction
