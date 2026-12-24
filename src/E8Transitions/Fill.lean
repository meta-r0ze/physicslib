import E8Transitions.Growth
import E8Substrate.Impedance

/-!
# Conditional capacity bounds in a homogeneous region

Count fixes N b³ = 1. The isotropic null cone fixes speed N/b in lattice
coordinates. Identifying that speed with unused bandwidth is an extra
transport law. Even the static `CountedEvents.metric_of_count` takes light
as a hypothesis. PM-2 §7 reads K as expected structural complexity of the load.

`continuous_budget` allows arbitrary stretch. `stretch_limit` needs a
minimum free bandwidth. `events_are_volume` is a rate identity at fixed
volume and supplies no update between configurations.
-/

noncomputable section
namespace E8Transitions.Fill
open E8Action.WeakField E8Action.CountedEvents

/-- For a direction with unit spatial norm, the isotropic null equation
has the same positive coordinate speed in every direction. -/
theorem null_speed {N b v : ℝ} (hN : 0 < N) (hb : 0 < b) (hv : 0 ≤ v) :
    -(N ^ 2) + b ^ 2 * v ^ 2 = 0 ↔ N = v * b := by
  constructor
  · intro h
    have e : (N - v*b) * (N + v*b) = 0 := by linear_combination -h
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (by positivity))
  · intro h
    rw [h]
    ring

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

/-- Effective deficit if propagation reads the free share. -/
theorem stretch_fills {ν K b : ℝ} (hν : 0 < ν) (hb : 0 < b) (h : b ^ 4 * clockSpeed ν K = 1) :
    K = ν * (1 - 1 / b ^ 4) := by
  unfold clockSpeed at h
  field_simp at h ⊢
  linear_combination -h

/-- **One doubling uses all channels but one.** -/
theorem one_doubling {K : ℝ} (h : (2 : ℝ) ^ 4 * clockSpeed (E8Substrate.E8Values.nu : ℝ) K = 1) : K = 15 := by
  rw [stretch_fills (by norm_num [E8Substrate.E8Values.nu]) two_pos h]
  norm_num [E8Substrate.E8Values.nu]

/-- Every stretch at least one fits a positive real free share. -/
theorem continuous_budget {b : ℝ} (hb : 1 ≤ b) :
    ∃ K : ℝ, 0 ≤ K ∧ K < 16 ∧ b ^ 4 * clockSpeed 16 K = 1 := by
  have hp : 1 ≤ b ^ 4 := one_le_pow₀ hb
  have h : 0 < b ^ 4 := by linarith
  refine ⟨16 - 16 / b ^ 4, sub_nonneg.mpr ((div_le_iff₀ h).mpr (by linarith)),
    sub_lt_self _ (by positivity), ?_⟩
  unfold clockSpeed
  field_simp
  ring

/-- If matter reserves M separately from the deficit K read by light,
one further free unit requires b⁴(1+M) ≤ 16. -/
theorem separate_reserve {b K M : ℝ} (budget : K + M + 1 ≤ 16)
    (h : b ^ 4 * clockSpeed 16 K = 1) : b ^ 4 * (1 + M) ≤ 16 := by
  unfold clockSpeed at h
  have e : b ^ 4 * (16 - K) = 16 := by linarith
  exact (mul_le_mul_of_nonneg_left (by linarith : 1 + M ≤ 16 - K)
    (show 0 ≤ b ^ 4 by positivity)).trans e.le

/-- A running clock alone gives strict positivity. A free unit gives the bound. -/
theorem stretch_limit {K b : ℝ} (hb : 0 < b) (h0 : 0 ≤ K) (hK : K ≤ 15)
    (h : b ^ 4 * clockSpeed (E8Substrate.E8Values.nu : ℝ) K = 1) : 1 ≤ b ∧ b ≤ 2 := by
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
theorem sites_follow_volume {K b n : ℝ} (hb : 0 < b) (hn : 0 ≤ n)
    (h0 : 0 ≤ K) (free : K ≤ 15)
    (h : b ^ 4 * clockSpeed (E8Substrate.E8Values.nu : ℝ) K = 1) :
    n * b ^ 3 / 8 ≤ n ∧ n ≤ n * b ^ 3 := by
  obtain ⟨h1, h2⟩ := stretch_limit hb h0 free h
  have a1 : 1 ≤ b ^ 3 := one_le_pow₀ h1
  have a2 : b ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ hb.le h2 3
  constructor <;> nlinarith

/-- **Events are volume.** `n` sites tick `1/N` times each in a unit of their own time. That is `V` events, for
every division of the region into sites. -/
theorem events_are_volume {N b : ℝ} (hN : N ≠ 0) (count : N * b ^ 3 = 1) (n : ℝ) : n / N = n * b ^ 3 := by
  rw [div_eq_iff hN]; linear_combination -n * count

end E8Transitions.Fill
