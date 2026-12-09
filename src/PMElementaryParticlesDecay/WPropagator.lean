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
The exact remainder below states the truncation. `transverse_bounds` brackets the transverse factor
for any normalized spectrum (any daughter masses) by its first moment; the massive-daughter moment
and the longitudinal term are values of defined continuum integrals (`DecayPremises`,
`tools/w_factor_check.py`), applied in `MuonDecay.w_application`.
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

/-- **The transverse W factor for any spectrum** (W1). For a normalized non-negative tree spectrum
`ρ` on `y = q²/m² ∈ [0, 1]` and `ε = m²/M_W² ≤ 1/2`, the transverse propagator factor
`∫ ρ(y)/(1 − εy)²` lies in `[1 + 2ε m₁, 1 + 2ε m₁ + 12ε²]`, with `m₁ = ∫ y ρ(y)` the spectrum's first
moment. This holds for any daughter masses: only `q² ≤ m²` is used. -/
theorem transverse_bounds (ρ : ℝ → ℝ) (hc : ContinuousOn ρ (Set.Icc 0 1))
    (h0 : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ρ y) (hn : ∫ y in (0 : ℝ)..1, ρ y = 1) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) :
    1 + 2 * ε * (∫ y in (0 : ℝ)..1, y * ρ y) ≤ ∫ y in (0 : ℝ)..1, ρ y * (1 / (1 - ε * y)) ^ 2 ∧
      ∫ y in (0 : ℝ)..1, ρ y * (1 / (1 - ε * y)) ^ 2 ≤
        1 + 2 * ε * (∫ y in (0 : ℝ)..1, y * ρ y) + 12 * ε ^ 2 := by
  have hu : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le zero_le_one
  have ii : ∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc 0 1) →
      IntervalIntegrable f MeasureTheory.volume 0 1 :=
    fun f hf => ContinuousOn.intervalIntegrable (by rw [hu]; exact hf)
  have hpos : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 < 1 - ε * y := fun y hy => by
    have := mul_le_mul hε hy.2 hy.1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    linarith
  have cw : ContinuousOn (fun y : ℝ => (1 / (1 - ε * y)) ^ 2) (Set.Icc 0 1) :=
    (continuousOn_const.div (by fun_prop) fun y hy => (hpos y hy).ne').pow 2
  have cid : ContinuousOn (fun y : ℝ => y) (Set.Icc 0 1) := continuousOn_id
  have i1 := ii ρ hc
  have iy := ii (fun y => y * ρ y) (cid.mul hc)
  have iw := ii (fun y => ρ y * (1 / (1 - ε * y)) ^ 2) (hc.mul cw)
  have ia := ii (fun y => ρ y * (1 + 2 * ε * y)) (hc.mul (by fun_prop))
  have ib := ii (fun y => ρ y * (1 + 2 * ε * y) + 12 * ε ^ 2 * ρ y)
    ((hc.mul (by fun_prop)).add (continuousOn_const.mul hc))
  have pt : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      ρ y * (1 + 2 * ε * y) ≤ ρ y * (1 / (1 - ε * y)) ^ 2 ∧
        ρ y * (1 / (1 - ε * y)) ^ 2 ≤ ρ y * (1 + 2 * ε * y) + 12 * ε ^ 2 * ρ y := by
    intro y hy
    have hz0 : 0 ≤ ε * y := mul_nonneg hε0 hy.1
    have hz1 : ε * y ≤ 1 / 2 := by
      have := mul_le_mul hε hy.2 hy.1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      linarith
    obtain ⟨a, b⟩ := remainder_bounds (ε * y) hz0 hz1
    have hzz : (ε * y) ^ 2 ≤ ε ^ 2 := by
      rw [mul_pow]
      have : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
      nlinarith [sq_nonneg ε]
    have hr := h0 y hy
    have ha := mul_nonneg hr a
    have hb := mul_le_mul_of_nonneg_left b hr
    have hc2 := mul_le_mul_of_nonneg_left hzz hr
    constructor <;> nlinarith
  have e1 : ∫ y in (0 : ℝ)..1, ρ y * (1 + 2 * ε * y) =
      1 + 2 * ε * ∫ y in (0 : ℝ)..1, y * ρ y := by
    have : (fun y => ρ y * (1 + 2 * ε * y)) = fun y => ρ y + (2 * ε) * (y * ρ y) := by
      funext y; ring
    rw [this, intervalIntegral.integral_add i1 (iy.const_mul _),
      intervalIntegral.integral_const_mul, hn]
  have e2 : ∫ y in (0 : ℝ)..1, (ρ y * (1 + 2 * ε * y) + 12 * ε ^ 2 * ρ y) =
      1 + 2 * ε * (∫ y in (0 : ℝ)..1, y * ρ y) + 12 * ε ^ 2 := by
    rw [intervalIntegral.integral_add ia (i1.const_mul _), intervalIntegral.integral_const_mul,
      e1, hn, mul_one]
  constructor
  · rw [← e1]
    exact intervalIntegral.integral_mono_on zero_le_one ia iw fun y hy => (pt y hy).1
  · rw [← e2]
    exact intervalIntegral.integral_mono_on zero_le_one iw ib fun y hy => (pt y hy).2

/-- **The W factor in an interval.** With `ε`, the first moment and the longitudinal term `L` in
intervals, the W factor `∫ ρ/(1 − εy)² + L` lies in
`[1 + 2 εₗ m₁ₗ + Lₗ, 1 + 2 εₕ m₁ₕ + 12 εₕ² + Lₕ]`. -/
theorem w_interval (ρ : ℝ → ℝ) (hc : ContinuousOn ρ (Set.Icc 0 1))
    (h0 : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ρ y) (hn : ∫ y in (0 : ℝ)..1, ρ y = 1)
    {ε εl εh ml mh L Ll Lh : ℝ} (hε : εl ≤ ε ∧ ε ≤ εh) (hεl : 0 ≤ εl) (hεh : εh ≤ 1 / 2)
    (hm : ml ≤ ∫ y in (0 : ℝ)..1, y * ρ y ∧ ∫ y in (0 : ℝ)..1, y * ρ y ≤ mh) (hml : 0 ≤ ml)
    (hL : Ll ≤ L ∧ L ≤ Lh) :
    1 + 2 * εl * ml + Ll ≤ (∫ y in (0 : ℝ)..1, ρ y * (1 / (1 - ε * y)) ^ 2) + L ∧
      (∫ y in (0 : ℝ)..1, ρ y * (1 / (1 - ε * y)) ^ 2) + L ≤
        1 + 2 * εh * mh + 12 * εh ^ 2 + Lh := by
  obtain ⟨t1, t2⟩ := transverse_bounds ρ hc h0 hn (ε := ε) (by linarith) (by linarith)
  set m1 := ∫ y in (0 : ℝ)..1, y * ρ y
  have p1 : εl * ml ≤ ε * m1 := mul_le_mul hε.1 hm.1 hml (by linarith)
  have p2 : ε * m1 ≤ εh * mh := mul_le_mul hε.2 hm.2 (by linarith) (by linarith)
  have p3 : ε ^ 2 ≤ εh ^ 2 := pow_le_pow_left₀ (by linarith) hε.2 2
  constructor <;> nlinarith

/-- Canonical first-order scalar-propagator factor for mass m and squared mediator mass. -/
def firstOrder (m W2 : ℝ) : ℝ := 1 + (3/5)*m^2/W2

end PMElementaryParticlesDecay.WPropagator
