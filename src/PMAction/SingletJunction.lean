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

end PMAction.SingletJunction
