import E8Transitions.Growth
import E8Substrate.Impedance

/-!
# When a stretched region needs new sites

A region where every site is alike has one clock factor `N` (what a lattice tick is worth on a clock there) and
one length factor `b` (what a lattice step is worth). Two rules already in use fix both.
* The count: a cell keeps its events, `N b³ = 1` (`Growth.count_kept_iff`).
* The light rule: light moves at the free share `f = 1 - K/ν` of a step per tick, `N = f b`.

Then:
* `clock_and_length`: `b⁴ f = 1` and `N⁴ = f³`. A round load splits its count between time and one direction and
  has the clock `√f`. An alike region has three directions, so its clock is `f^(3/4)`.
* `stretch_fills`: a stretch uses capacity: `K/ν = 1 - 1/b⁴`. It needs no matter.
* `one_doubling`: at `ν = 16` a stretch by two uses 15 channels and leaves one. `stretch_limit`: with whole channels
  and a clock that still runs, a site cannot stretch by more than two.
* `sites_follow_volume`: so a region of volume `V` has between `V/8` and `V` sites. Growth without bound needs new
  sites, in proportion to volume.
* `events_are_volume`: a region of `n` sites has `n/N = V` events per unit of its own time, however it is divided.
  So new sites add no events. They turn extra ticks into extra sites.

**Readings:** the count and the light rule of `CountedEvents`, used for an alike region; a channel is used whole.
-/

noncomputable section
namespace E8Transitions.Fill
open E8Action.WeakField E8Action.CountedEvents

/-- **The clock and length of an alike region.** -/
theorem clock_and_length {N b f : ℝ} (hN : 0 < N) (hb : 0 < b) (x : E8Action.CapacityMetric.Point)
    (count : events (![fun _ => -N ^ 2, fun _ => b ^ 2, fun _ => b ^ 2, fun _ => b ^ 2]) x = 1)
    (light : N = f * b) : b ^ 4 * f = 1 ∧ N ^ 4 = f ^ 3 := by
  have h := (Growth.count_kept_iff hb hN x).mp count
  have h1 : N * b ^ 3 = 1 := by rw [h]; field_simp
  have h2 : b ^ 4 * f = 1 := by rw [light] at h1; linear_combination h1
  refine ⟨h2, ?_⟩
  have : f ^ 3 * (b ^ 4 * f) = f ^ 3 := by rw [h2, mul_one]
  rw [light]; linear_combination this

/-- **A stretch uses capacity.** -/
theorem stretch_fills {ν K b : ℝ} (hν : 0 < ν) (hb : 0 < b) (h : b ^ 4 * clockSpeed ν K = 1) :
    K = ν * (1 - 1 / b ^ 4) := by
  unfold clockSpeed at h
  field_simp at h ⊢
  linear_combination -h

/-- **One doubling uses all channels but one.** -/
theorem one_doubling {K : ℝ} (h : (2 : ℝ) ^ 4 * clockSpeed (E8Substrate.E8Values.nu : ℝ) K = 1) : K = 15 := by
  rw [stretch_fills (by norm_num [E8Substrate.E8Values.nu]) two_pos h]
  norm_num [E8Substrate.E8Values.nu]

/-- **A site stretches at most by two.** Channels are used whole and at least one stays free. -/
theorem stretch_limit {K : ℕ} {b : ℝ} (hb : 0 < b) (free : K < E8Substrate.E8Values.nu)
    (h : b ^ 4 * clockSpeed (E8Substrate.E8Values.nu : ℝ) K = 1) : 1 ≤ b ∧ b ≤ 2 := by
  have hK : (K : ℝ) ≤ 15 := by
    have : K ≤ 15 := by have : E8Substrate.E8Values.nu = 16 := rfl; omega
    exact_mod_cast this
  have h0 : (0 : ℝ) ≤ K := K.cast_nonneg
  have e : b ^ 4 * (16 - K) = 16 := by
    have : clockSpeed (E8Substrate.E8Values.nu : ℝ) K = (16 - K) / 16 := by
      norm_num [clockSpeed, E8Substrate.E8Values.nu]
    rw [this] at h; linarith
  have p : 0 < b ^ 4 := by positivity
  constructor
  · by_contra hc
    push Not at hc
    have : b ^ 4 < 1 := pow_lt_one₀ hb.le hc (by norm_num)
    nlinarith
  · by_contra hc
    push Not at hc
    have : (2 : ℝ) ^ 4 < b ^ 4 := pow_lt_pow_left₀ hc (by norm_num) (by norm_num)
    nlinarith

/-- **Sites follow volume.** A region of `n` sites has volume `V = n b³`. -/
theorem sites_follow_volume {K : ℕ} {b n : ℝ} (hb : 0 < b) (hn : 0 ≤ n)
    (free : K < E8Substrate.E8Values.nu)
    (h : b ^ 4 * clockSpeed (E8Substrate.E8Values.nu : ℝ) K = 1) :
    n * b ^ 3 / 8 ≤ n ∧ n ≤ n * b ^ 3 := by
  obtain ⟨h1, h2⟩ := stretch_limit hb free h
  have a1 : 1 ≤ b ^ 3 := one_le_pow₀ h1
  have a2 : b ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ hb.le h2 3
  constructor <;> nlinarith

/-- **Events are volume.** `n` sites tick `1/N` times each in a unit of their own time. That is `V` events, for
every division of the region into sites. -/
theorem events_are_volume {N b : ℝ} (hN : N ≠ 0) (count : N * b ^ 3 = 1) (n : ℝ) : n / N = n * b ^ 3 := by
  rw [div_eq_iff hN]; linear_combination -n * count

end E8Transitions.Fill
