import E8Transitions.LoadCurve
import E8PConstants.Format
import E8PConstants.Experimental
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# `--growth`: the growth law beside the measured numbers

`E8Transitions.LoadCurve.one_curve`: for each load the slowing and the rate times the age lie on one curve, `slowingOf u` and `ageOf u`. The share of curvature is one less twice the slowing (`curved_share`). Nothing here is a separate model. This file takes the points `u = sinh (n log 2 / 2)`,
where the curve is a fraction and `log 2`, and prints them with certified bounds (`point_certified`). The measured numbers are those of the rows `hubble_age` and `deceleration_q0`.
-/

namespace E8PConstants.Growth
open E8Transitions.LoadCurve

/-- The slowing at the point `n`. -/
def slowingQ (n : ℕ) : ℚ := 2 / (2 ^ n + (2 ^ n)⁻¹ + 2)

/-- The rate times the age at the point `n`, for a value `l` of `log 2`. -/
def ageQ (n : ℕ) (l : ℚ) : ℚ := (2 ^ n - (2 ^ n)⁻¹) / 4 * ((2 ^ n - (2 ^ n)⁻¹) / 4 - n * l / 2) / ((2 ^ n + (2 ^ n)⁻¹ - 2) / 4) ^ 2

/-- The share of curvature at the point `n` (`curved_share`). -/
def curvedQ (n : ℕ) : ℚ := 1 - 2 * slowingQ n

/-- Bounds of `log 2`. -/
def logLow : ℚ := 6931471803 / 10000000000
def logHigh : ℚ := 6931471808 / 10000000000

/-- **The printed points are on the curve.** -/
theorem point_certified (n : ℕ) (hn : 0 < n) : ∃ u : ℝ, 0 < u ∧ slowingOf u = slowingQ n ∧ (ageQ n logHigh : ℝ) < ageOf u ∧ ageOf u < (ageQ n logLow : ℝ) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have l := Real.log_pos one_lt_two
  have x0 : 0 < (n : ℝ) * Real.log 2 / 2 := by positivity
  have hy : (2 : ℝ) ^ n = Real.exp (2 * ((n : ℝ) * Real.log 2 / 2)) := by
    rw [show 2 * ((n : ℝ) * Real.log 2 / 2) = Real.log 2 * n by ring, Real.exp_mul, Real.exp_log two_pos, Real.rpow_natCast]
  obtain ⟨a, b⟩ := curve_point x0 hy
  have y1 : (1 : ℝ) < 2 ^ n := one_lt_pow₀ one_lt_two hn.ne'
  have i1 : ((2 : ℝ) ^ n)⁻¹ < 1 := inv_lt_one_of_one_lt₀ y1
  have p : 0 < ((2 : ℝ) ^ n - (2 ^ n)⁻¹) / 4 := by linarith
  have q : 0 < (((2 : ℝ) ^ n + (2 ^ n)⁻¹ - 2) / 4) ^ 2 := by
    have : (2 : ℝ) ^ n * (2 ^ n)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
    have : 0 < (2 : ℝ) ^ n + (2 ^ n)⁻¹ - 2 := by nlinarith [inv_pos.2 (by positivity : (0 : ℝ) < 2 ^ n)]
    positivity
  refine ⟨_, Real.sinh_pos_iff.2 x0, by rw [a, slowingQ]; push_cast; ring, ?_, ?_⟩ <;> rw [b, ageQ] <;> push_cast
  · refine div_lt_div_of_pos_right (mul_lt_mul_of_pos_left ?_ p) q
    have : Real.log 2 < (logHigh : ℝ) := by have := Real.log_two_lt_d9; norm_num [logHigh] at this ⊢; linarith
    nlinarith
  · refine div_lt_div_of_pos_right (mul_lt_mul_of_pos_left ?_ p) q
    have : (logLow : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; norm_num [logLow] at this ⊢; linarith
    nlinarith

/-- The points that are printed, from much load to little. -/
def points : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8]

private def padL (s : String) (w : Nat) : String := String.ofList (List.replicate (w - s.length) ' ') ++ s
private def padR (s : String) (w : Nat) : String := s ++ String.ofList (List.replicate (w - s.length) ' ')

/-- How far a measured value is outside a range, in its own errors. -/
private def outside (r : ExpRef) (lo hi : Rat) : String :=
  if r.value < lo then s!"{ratDecimal ((lo - r.value) / r.uncertainty) 1}σ below"
  else if hi < r.value then s!"{ratDecimal ((r.value - hi) / r.uncertainty) 1}σ above"
  else "inside"

/-- The two neighbouring points of the curve for a measured value, as text for the other number. The curve falls all the way (`curve_falls`), so a value between two points has its partner between theirs. -/
private def partner (key other : ℕ → Rat) (first last : Rat × Rat) (v : Rat) : String :=
  let row := first :: (points.map fun n => (key n, other n)) ++ [last]
  let hit := (row.zip row.tail).find? fun (a, b) => (a.1 ≤ v && v ≤ b.1) || (b.1 ≤ v && v ≤ a.1)
  match hit with
  | some (a, b) => s!"{ratDecimal (min a.2 b.2) 3} to {ratDecimal (max a.2 b.2) 3}"
  | none => "not on the curve"

def growthTable : List String :=
  let line (r : ExpRef) (lo hi : Rat) (p : String) :=
    s!"  {padR (ratDecimal r.value 4 ++ " ± " ++ ratDecimal r.uncertainty 4) 20}{padR (outside r lo hi) 14}{padR p 24}{r.citation}"
  let mid (n : ℕ) : Rat := ageQ n logLow
  ["Growth on E8 (E8Transitions.LoadCurve): things part from one place, and a load slows them.",
   "basis = Cosmology (SCOPE.md#cosmology). The amount of matter is not an input: it drops out (one_curve).",
   "The curve has no free number. Shown as context and not scored.", "",
   "The curve (point_certified; the ends are the limits of no load and of all load, OneLaw.age_between, slowing_between)",
   s!"  {padL "slowing q₀" 12}{padL "rate × age" 14}{padL "curvature Ω_K" 16}",
   s!"  {padL "1/2" 12}{padL "2/3" 14}{padL "0" 16}"] ++
  points.map (fun n => s!"  {padL (ratDecimal (slowingQ n) 5) 12}{padL (ratDecimal (mid n) 5) 14}{padL (ratDecimal (curvedQ n) 5) 16}") ++
  [s!"  {padL "0" 12}{padL "1" 14}{padL "1" 16}", "",
   "Measured rate × age. The curve allows 2/3 to 1.",
   s!"  {padR "value" 20}{padR "range" 14}{padR "slowing it asks for" 24}source"] ++
  (expRefs .hubbleAge).map (fun r => line r (2/3) 1 (partner mid slowingQ (2/3, 1/2) (1, 0) r.value)) ++
  ["", "Measured slowing. The curve allows 0 to 1/2.",
   s!"  {padR "value" 20}{padR "range" 14}{padR "rate × age it asks for" 24}source"] ++
  (expRefs .deceleration).map (fun r => line r 0 (1/2) (partner slowingQ mid (1/2, 2/3) (0, 1) r.value)) ++
  ["", "Measured share of curvature. The curve allows 0 to 1. A flat sky asks for the rate × age 2/3 (flat_age).",
   s!"  {padR "value" 20}{padR "range" 14}{padR "rate × age it asks for" 24}source"] ++
  curvatureRefs.map (fun r => line r 0 1 (partner curvedQ mid (0, 2/3) (1, 1) r.value)) ++
  ["", "To pass, each number has to be inside, and has to be what the others ask for.",
   "The measured values depend on the model that is fitted, and share data (Experimental.lean has the sources).",
   "The test with the measured distances themselves is tools/supernova_test.py. Its result is in src/E8Transitions/TODO.md."]

end E8PConstants.Growth
