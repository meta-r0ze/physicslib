import PMElementaryParticlesDecay.RadiativeFactor

/-!
# First-order propagator moment on the massless contact spectrum

The charged-current pairing in `MuonAmplitude.amplitude_matches` is `(k,p)` and
`(pe,kbar)`: the W momentum is `p-k = pe+kbar`, not the neutrino-pair momentum
`p-pe`. The contact squared amplitude is symmetric under exchanging the two
massless daughters `pe` and `k` (`recoil_exchange`). The same pair average and
massless measure used in `MuonRate` can therefore be used with `k` as recoil.
This uses the existing contact-amplitude/measure premises, not an SM rate input.
The recoil spectrum is `F0(y)` with y=(p-k)^2/m^2; its mean is 3/10.
Squaring the scalar propagator gives a first-order coefficient twice that mean.
The exact remainder below states the truncation; massive-daughter and longitudinal
current contributions are not derived by this massless scalar-propagator result.
-/
noncomputable section
namespace PMElementaryParticlesDecay.WPropagator
open RadiativeFactor

/-- Exchange the recoil electron and muon neutrino in the contact spin sum. -/
theorem recoil_exchange (G : ℝ) (p pe k kbar : Fin 4 → ℝ) :
    64 * G^2 * MuonRate.mdot p kbar * MuonRate.mdot pe k =
      64 * G^2 * MuonRate.mdot p kbar * MuonRate.mdot k pe := by
  unfold MuonRate.mdot
  ring

/-- Equality of momentum transfers follows from conservation, not a pair relabelling. -/
theorem momentum_transfer (p pe k kbar : Fin 4 → ℝ) (h : p = pe + k + kbar) :
    p - k = pe + kbar := by
  rw [h]
  abel

/-- The first normalized invariant-mass moment of the tree recoil spectrum. -/
theorem first_moment : ∫ y in (0 : ℝ)..1, y * F0 y = 3 / 10 := by
  have he : (fun y : ℝ => y * F0 y) = fun y => 2*y^1 - 6*y^3 + 4*y^4 := by
    funext y
    unfold F0
    ring
  rw [he, intervalIntegral.integral_add, intervalIntegral.integral_sub,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow,
    integral_pow, integral_pow]
  · norm_num
  all_goals apply Continuous.intervalIntegrable; fun_prop

/-- Coefficient in the rate: two times the mean transfer, divided by total tree weight. -/
theorem coefficient :
    2 * (∫ y in (0 : ℝ)..1, y * F0 y) / (∫ y in (0 : ℝ)..1, F0 y) = 3 / 5 := by
  rw [first_moment, F0_integral]
  norm_num

/-- Exact squared-propagator remainder, with z=q^2/M_W^2. -/
theorem squared_remainder (z : ℝ) (hz : z ≠ 1) :
    (1 / (1-z))^2 = 1 + 2*z + z^2*(3-2*z)/(1-z)^2 := by
  have h : 1-z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  field_simp
  ring

/-- Integration of the first-order squared propagator against the tree spectrum. -/
theorem integrated_first_order (r : ℝ) :
    (∫ y in (0 : ℝ)..1, (1 + 2*r*y) * F0 y) = 1 + (3/5)*r := by
  have he : (fun y : ℝ => (1 + 2*r*y) * F0 y) =
      fun y => F0 y + (2*r) * (y * F0 y) := by funext y; ring
  rw [he, intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    F0_integral, first_moment]
  · ring
  all_goals apply Continuous.intervalIntegrable; unfold F0; fun_prop

/-- **The truncation is second order and small** (bridge task B5): for `0 ≤ z ≤ 1/2` the squared
propagator beyond its first order lies in `[0, 12 z²]`. With `z = q²/M_W² ≤ m²/M_W²` and the tree
spectrum normalized (`F0_integral`, `F0 ≥ 0`), the integrated remainder of the rate factor is at most
`12 (m/M_W)⁴`: about `3.5e-11` for the muon, far inside the lifetime enclosure. -/
theorem remainder_bounds (z : ℝ) (h0 : 0 ≤ z) (h1 : z ≤ 1 / 2) :
    0 ≤ (1 / (1 - z)) ^ 2 - (1 + 2 * z) ∧ (1 / (1 - z)) ^ 2 - (1 + 2 * z) ≤ 12 * z ^ 2 := by
  have hz : z ≠ 1 := by intro h; linarith
  rw [squared_remainder z hz]
  have hd : 0 < (1 - z) ^ 2 := by positivity
  have hd4 : 1 / 4 ≤ (1 - z) ^ 2 := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - z - 1 / 2) (by linarith : (0:ℝ) ≤ 1 - z + 1 / 2)]
  have hn : 0 ≤ z ^ 2 * (3 - 2 * z) := mul_nonneg (sq_nonneg z) (by linarith)
  constructor
  · have := div_nonneg hn hd.le
    linarith
  · have hle : z ^ 2 * (3 - 2 * z) / (1 - z) ^ 2 ≤ 12 * z ^ 2 := by
      rw [div_le_iff₀ hd]
      nlinarith [mul_le_mul_of_nonneg_left hd4 (sq_nonneg z), mul_nonneg h0 (sq_nonneg z)]
    linarith

/-- Canonical first-order scalar-propagator factor for mass m and squared mediator mass. -/
def firstOrder (m W2 : ℝ) : ℝ := 1 + (3/5)*m^2/W2

end PMElementaryParticlesDecay.WPropagator
