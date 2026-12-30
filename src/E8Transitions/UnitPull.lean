import E8Transitions.SuddenLight
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# How hard a moving charge pulls on a wave of light

`SuddenLight` has a wave with the units `0, 1, 2, …`, and a charge that adds or takes a unit with the strength `ω d`. Here `d` comes from the bill of the links.

One wave has an amplitude `x` and a number `p` that belongs to it, with `x p − p x = i`. The bill is `(q p² + (ω²/q) x²)/2`: `q` is the price of a unit on a link, and the wave has the rate `ω`. A charge with the current `v` across the wave adds `−v x`.

* `units`: with `u = √(q/(2ω))` the bill is `ω (a† a + 1/2)`, where `x = u (a + a†)`. So the units of `SuddenLight` are the units of the links.
* `pull`: **the current adds `−v √(q/(2ω)) (a + a†)`.** This is the size `e v/√(2ω)` with `e² = q`. In `SuddenLight.energy` it is `d = v √(q/(2ω))/ω` (`strength`).

**What goes in.** `v` is the group speed of the charge (`Current.velocity`), and `q n²/2` is the price of a link (SCOPE). The flux is so small that its price is a square; the whole numbers on the links do not show then (`tools/whole_numbers.py`). For a wave on many links `v` has the share of one link in it, and the sum over the links is `Write.soft_count`. The charge does not recoil.
-/

namespace E8Transitions.UnitPull
open Complex

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- Take a unit away. -/
noncomputable def take (u : ℂ) (x p : R) : R := (1 / (2 * u)) • x + (I * u) • p
/-- Add a unit. -/
noncomputable def add (u : ℂ) (x p : R) : R := (1 / (2 * u)) • x - (I * u) • p

/-- The amplitude is the sum of the two. -/
theorem amplitude {u : ℂ} (hu : u ≠ 0) (x p : R) : x = u • (take u x p + add u x p) := by
  rw [take, add, show (1 / (2 * u)) • x + (I * u) • p + ((1 / (2 * u)) • x - (I * u) • p) = (1 / (2 * u) + 1 / (2 * u)) • x by rw [add_smul]; abel, smul_smul]
  rw [show u * (1 / (2 * u) + 1 / (2 * u)) = 1 by field_simp; norm_num, one_smul]

/-- One unit more or less: `a a† − a† a = 1`. -/
theorem one_unit {u : ℂ} (hu : u ≠ 0) {x p : R} (h : x * p - p * x = I • (1 : R)) :
    take u x p * add u x p - add u x p * take u x p = 1 := by
  have e : take u x p * add u x p - add u x p * take u x p = (-(2 * (1 / (2 * u)) * (I * u))) • (x * p - p * x) := by
    simp only [take, add, add_mul, mul_add, sub_mul, mul_sub, smul_mul_smul_comm]
    module
  rw [e, h, smul_smul, show -(2 * (1 / (2 * u)) * (I * u)) * I = 1 by field_simp; linear_combination -I_mul_I, one_smul]

/-- **The bill of a wave on the links counts units of `ω`**, with half a unit over. -/
theorem units {u q ω : ℂ} (hu : u ≠ 0) (hq : q ≠ 0) (size : 2 * ω * u ^ 2 = q) {x p : R} (h : x * p - p * x = I • (1 : R)) :
    (q / 2) • (p * p) + (ω ^ 2 / q / 2) • (x * x) = ω • (add u x p * take u x p + (1 / 2 : ℂ) • (1 : R)) := by
  have hω : ω ≠ 0 := fun z => hq (by rw [← size, z]; ring)
  have e : add u x p * take u x p = (1 / (2 * u) * (1 / (2 * u))) • (x * x) + (1 / (2 * u) * (I * u)) • (x * p - p * x) - (I * u * (I * u)) • (p * p) := by
    simp only [take, add, sub_mul, mul_add, smul_mul_smul_comm]
    module
  rw [e, h, smul_smul]
  have a : ω ^ 2 / q / 2 = ω * (1 / (2 * u) * (1 / (2 * u))) := by rw [← size]; field_simp
  have b : q / 2 = -(ω * (I * u * (I * u))) := by rw [← size]; linear_combination (ω * u ^ 2) * I_mul_I
  have c : 1 / (2 * u) * (I * u) * I = -(1 / 2) := by field_simp; linear_combination I_mul_I
  rw [a, b, c]
  module

/-- **The pull of a current** on the units. -/
theorem pull {u : ℂ} (hu : u ≠ 0) (v : ℂ) (x p : R) : -(v • x) = -((v * u) • (take u x p + add u x p)) := by
  rw [mul_smul, ← amplitude hu]

/-- The size in `SuddenLight`: `(ω d)² = v² q/(2ω)`, so `d² = q v²/(2 ω³)`. -/
theorem strength {q ω v d : ℝ} (hω : 0 < ω) (hq : 0 ≤ q) (hd : ω * d = v * √(q / (2 * ω))) :
    d ^ 2 = q * v ^ 2 / (2 * ω ^ 3) := by
  have s : √(q / (2 * ω)) ^ 2 = q / (2 * ω) := Real.sq_sqrt (by positivity)
  have e : ω ^ 2 * d ^ 2 = v ^ 2 * (q / (2 * ω)) := by rw [← mul_pow, hd, mul_pow, s]
  field_simp at e ⊢
  linear_combination e

end E8Transitions.UnitPull
