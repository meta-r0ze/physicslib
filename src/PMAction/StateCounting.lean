import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Counting the substrate's momentum states (bridge task B1)

On a periodic torus of side `L` the substrate's momenta are `2π c/L`, `c ∈ ℤ` per direction
(`RealSpaceFourier`: `kOf = 2πc/(n+1)` in lattice units). This module counts them.

* `mem_modes`: the integers `c` in `Ico ⌈L a/(2π)⌉ ⌈L b/(2π)⌉` are exactly those with
  `a ≤ 2πc/L < b`.
* `modeCount_bounds`: their number lies within one of `L (b − a)/(2π)`.
* `modeDensity_tendsto`: so `modeCount · (2π/L) → b − a` as the torus grows: one state per
  `2π/L` of momentum.
* `boxDensity_tendsto`: in three directions, `count · (2π/L)³ → ` the box volume: the number of
  states in a momentum box is `V · vol/(2π)³`, `V = L³`. This is the `d³p/(2π)³` of every
  phase-space integral (`PMElementaryParticlesDecay.ContinuumPair`, `PolarMeasure`), read from the
  substrate's own states.

With `PMElementaryParticlesDecay.RecordNormalization` (the `1/(2E)` and flux are the records' unit
normalization) this closes the measure premises of the decay registry. A Riemann-sum limit for
general continuous integrands follows from box counting by the usual squeeze; it is not restated
here.
-/

noncomputable section
namespace PMAction.StateCounting
open Filter Topology

/-- The torus momenta in `[a, b)`, as integer labels. -/
def modes (L a b : ℝ) : Finset ℤ := Finset.Ico ⌈L * a / (2 * Real.pi)⌉ ⌈L * b / (2 * Real.pi)⌉

/-- **These are exactly the torus momenta in `[a, b)`.** -/
theorem mem_modes {L a b : ℝ} (hL : 0 < L) (c : ℤ) :
    c ∈ modes L a b ↔ a ≤ 2 * Real.pi * c / L ∧ 2 * Real.pi * c / L < b := by
  have hp : 0 < 2 * Real.pi := by positivity
  unfold modes
  rw [Finset.mem_Ico, Int.ceil_le, Int.lt_ceil, div_le_iff₀ hp, lt_div_iff₀ hp,
    le_div_iff₀ hL, div_lt_iff₀ hL]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The number of torus momenta in `[a, b)`. -/
def modeCount (L a b : ℝ) : ℕ := (modes L a b).card

/-- **The count is within one of `L (b − a)/(2π)`.** -/
theorem modeCount_bounds {L a b : ℝ} (hL : 0 < L) (hab : a ≤ b) :
    L * (b - a) / (2 * Real.pi) - 1 ≤ modeCount L a b ∧
      (modeCount L a b : ℝ) ≤ L * (b - a) / (2 * Real.pi) + 1 := by
  have hp : 0 < 2 * Real.pi := by positivity
  set x := L * a / (2 * Real.pi)
  set y := L * b / (2 * Real.pi)
  have hxy : x ≤ y := by
    simp only [x, y]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hab hL.le) hp.le
  have hc : ⌈x⌉ ≤ ⌈y⌉ := Int.ceil_mono hxy
  have hz : (((⌈y⌉ - ⌈x⌉).toNat : ℤ) : ℝ) = ((⌈y⌉ - ⌈x⌉ : ℤ) : ℝ) := by
    rw [Int.toNat_of_nonneg (by omega)]
  have hcard : (modeCount L a b : ℝ) = ((⌈y⌉ - ⌈x⌉ : ℤ) : ℝ) := by
    unfold modeCount modes
    rw [Int.card_Ico, ← hz, Int.cast_natCast]
  have hdiff : L * (b - a) / (2 * Real.pi) = y - x := by simp only [x, y]; ring
  have h1 := Int.le_ceil x
  have h2 := Int.ceil_lt_add_one x
  have h3 := Int.le_ceil y
  have h4 := Int.ceil_lt_add_one y
  rw [hcard, hdiff]
  push_cast
  constructor <;> linarith

/-- **One state per `2π/L` of momentum**, as the torus grows. -/
theorem modeDensity_tendsto {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun L : ℝ => (modeCount L a b : ℝ) * (2 * Real.pi / L)) atTop (𝓝 (b - a)) := by
  have hp : 0 < 2 * Real.pi := by positivity
  have hlim : Tendsto (fun L : ℝ => 2 * Real.pi / L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hlo : Tendsto (fun L : ℝ => (b - a) - 2 * Real.pi / L) atTop (𝓝 (b - a)) := by
    simpa using tendsto_const_nhds.sub hlim
  have hhi : Tendsto (fun L : ℝ => (b - a) + 2 * Real.pi / L) atTop (𝓝 (b - a)) := by
    simpa using tendsto_const_nhds.add hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with L hL
    have hb := (modeCount_bounds hL hab).1
    have hq : 0 < 2 * Real.pi / L := div_pos hp hL
    have hL0 : L ≠ 0 := hL.ne'
    have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
    have : (L * (b - a) / (2 * Real.pi) - 1) * (2 * Real.pi / L) = (b - a) - 2 * Real.pi / L := by
      field_simp
      try ring
    nlinarith
  · filter_upwards [eventually_gt_atTop 0] with L hL
    have hb := (modeCount_bounds hL hab).2
    have hq : 0 < 2 * Real.pi / L := div_pos hp hL
    have hL0 : L ≠ 0 := hL.ne'
    have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
    have : (L * (b - a) / (2 * Real.pi) + 1) * (2 * Real.pi / L) = (b - a) + 2 * Real.pi / L := by
      field_simp
      try ring
    nlinarith

/-- **States in a momentum box**: `count · (2π/L)³ → ` the box volume. -/
theorem boxDensity_tendsto {a b : Fin 3 → ℝ} (hab : ∀ i, a i ≤ b i) :
    Tendsto (fun L : ℝ => ((modeCount L (a 0) (b 0) * modeCount L (a 1) (b 1) *
        modeCount L (a 2) (b 2) : ℕ) : ℝ) * (2 * Real.pi / L) ^ 3) atTop
      (𝓝 ((b 0 - a 0) * (b 1 - a 1) * (b 2 - a 2))) := by
  have h := ((modeDensity_tendsto (hab 0)).mul (modeDensity_tendsto (hab 1))).mul
    (modeDensity_tendsto (hab 2))
  refine h.congr fun L => ?_
  push_cast
  ring

end PMAction.StateCounting
