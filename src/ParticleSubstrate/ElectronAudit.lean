import ParticleSubstrate.RecordMotion

/-!
# The electron's coin, its units and its motion

An audit. It changes no coin, no rate and no value.

**Units.** The walk's Hamiltonian has one unit of energy and one step of the lattice.
* `ElectronCoin` reads the gap as the electron's mass: `gap = 1`. Its hop is one step in one electron unit of time.
* `RootFermion` reads a gap `a μ` as the mass `μ` on a lattice of the step `a`. `coin_is_unit_step`: for `μ = 1` the coin `1` is the step `a = 1`.
* `ClockAxis`: one tick is one step along time, so the tick is `a`. `ClockScale.recordTick`: the tick is `1/43`. `tick_is_not_step`: **these two disagree. This is the first place.**
  The gap and the tick are used with `a = 1`, and the path of light with `a = 1/43`. `Timeline` finds the source: how long a pass takes.
* A speed of the walk against the speed of its own massless state has no unit. So `RecordMotion.electron_speed` does not come from a mix of units. `RecordMotion.record_tick` compares with one hop for each
  tick, and that is the mix above.

**The exact tick.** `tools/serial_curvature.py` takes the ordered product of the 24 roots and the coin, with no Hamiltonian. The rest level is `0.999912`, and `c²` is `−0.2035`, against `−0.2032` for the
Hamiltonian. The sign is not an effect of the step. The same product with a tick of one hop is far from its Hamiltonian: at the gap `1/43` the rest level is `0.318`. So a new coin alone is no repair.

**Must rest be lowest?** No theorem here asks for it. A mode is kept at each momentum (`RayPersistence`), and the walk is the same at every site, so it keeps the momentum. A fall to a wave of less energy needs
something that takes the momentum. `no_light_decay`: on an axis, light cannot. The energy that is set free is always less than the momentum. So the state at rest is safe, against light alone.

**The detuning.**
* `flat_restores_doublers`: if the detuning is the same at all momenta on an axis, then the state at `π` has the energy of the state at rest. So a fixed detuning brings back the unwanted waves, for every rate and coin.
* `speed_matches_iff`: it is not needed. The speed of light needs only `v² = 1 + b g δ/√(δ² + 1/4)`. `speed_needs_mass`: with the rates of `FixedWalk` this fails for each coin below the Wilson point.
  So either the rates follow the mass, or the gap for each hop is small. No pillar here gives the first.
-/

noncomputable section
namespace ParticleSubstrate.ElectronAudit
open E8Action WilsonRoots FixedWalk RecordMotion

/-! ## Units -/

/-- **The electron's coin is the lattice step `1`** in the reading of `RootFermion`. -/
theorem coin_is_unit_step {a : ℝ} (ha : 0 ≤ a) : W fixedRates - RootFermion.detuneFor a 1 = 1 ↔ a = 1 := by
  have w : W fixedRates = 1 + √2 := fixedWilsonPoint_eq
  rw [w]
  unfold RootFermion.detuneFor
  rw [mul_one]
  constructor
  · intro h
    have e : √(a * (a + 1)) = √2 := by linarith
    have := (Real.sqrt_inj (by positivity) (by norm_num)).1 e
    nlinarith
  · rintro rfl; norm_num

/-- **The step is not the tick.** With the step `a` for the coin, the tick as one step along time is `1`. The record's tick is `1/43`. -/
theorem tick_is_not_step {a : ℝ} (ha : 0 ≤ a) (coin : W fixedRates - RootFermion.detuneFor a 1 = 1) :
    a ≠ E8Substrate.ClockScale.recordTick.electronUnits := by
  rw [(coin_is_unit_step ha).1 coin]
  have : E8Substrate.ClockScale.recordTick.electronUnits = 1 / (E8Substrate.E8Values.Delta : ℝ) := rfl
  rw [this, E8Substrate.E8Values.Delta_eq]; norm_num

/-! ## Light cannot take the energy -/

/-- **The energy set free is less than the momentum.** `t` is the momentum of the wave after the fall. Light that takes it has at least the energy `t`. -/
theorem no_light_decay (j : Fin 3) {t : ℝ} (h0 : 0 < t) : 1 < √(walkSq 1 j t) + t := by
  have w : W fixedRates - 1 = √2 := by have := fixedWilsonPoint_eq; unfold fixedWilsonPoint at this; linarith
  have one : (1.41 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have two : √2 < (1.42 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have form : walkSq 1 j t = Real.sin t ^ 2 + DetuningGap.lightGap (√2 + curvature fixedRates * (Real.cos t - 1)) ^ 2 := by
    unfold walkSq; rw [axis_light_formula, w, fixed_constraints.2.1, one_mul]
  have b1 : curvature fixedRates < 1.29 := by rw [walk_curvature]; linarith
  have b0 : 0 < curvature fixedRates := by rw [walk_curvature]; positivity
  rcases lt_or_ge 1 t with h | h
  · linarith [Real.sqrt_nonneg (walkSq 1 j t)]
  · have c : 1 - t ^ 2 / 2 ≤ Real.cos t := Real.one_sub_sq_div_two_le_cos
    set D := √2 + curvature fixedRates * (Real.cos t - 1) with hD
    have hc : Real.cos t ≤ 1 := Real.cos_le_one t
    have s2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have D1 : √2 - 0.645 * t ^ 2 ≤ D := by rw [hD]; nlinarith
    have g : 1 - t < DetuningGap.lightGap D := by
      have p : 0 < D := by nlinarith
      unfold DetuningGap.lightGap
      have : 3 / 2 - t < √(D ^ 2 + 1 / 4) := by
        refine Real.lt_sqrt_of_sq_lt ?_
        have t2 : t ^ 2 ≤ t := by nlinarith
        have k : (√2 - 0.645 * t ^ 2) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by nlinarith) D1 2
        have r : √2 * t ^ 2 ≤ 1.42 * t ^ 2 := by nlinarith [sq_nonneg t]
        nlinarith [sq_nonneg (t ^ 2)]
      linarith
    have s : DetuningGap.lightGap D ≤ √(walkSq 1 j t) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [form]; nlinarith [sq_nonneg (Real.sin t)]
    linarith

/-! ## The detuning -/

/-- The square of the light energy on an axis, for any rates and any coin. -/
def lightSq (a : Fin 3 → ℝ) (m0 : ℝ) (j : Fin 3) (t : ℝ) : ℝ :=
  (∑ i, vector a (Pi.single j t) i ^ 2) + DetuningGap.lightGap (scalar a (Pi.single j t) - m0) ^ 2

/-- **A fixed detuning brings back the unwanted waves.** -/
theorem flat_restores_doublers (a : Fin 3 → ℝ) (m0 : ℝ) (j : Fin 3)
    (flat : ∀ t, scalar a (Pi.single j t) = scalar a (Pi.single j 0)) :
    curvature a = 0 ∧ lightSq a m0 j Real.pi = lightSq a m0 j 0 := by
  have f := flat Real.pi
  rw [scalar_axis, scalar_axis, Real.cos_pi, Real.cos_zero] at f
  have b : curvature a = 0 := by linarith
  refine ⟨b, ?_⟩
  unfold lightSq
  rw [axis_light_formula, axis_light_formula, b]
  simp

/-- **What the speed of light asks for.** -/
theorem speed_matches_iff (a : Fin 3 → ℝ) (m0 : ℝ) : squaredSpeed a m0 = 1 ↔
    velocity a ^ 2 = 1 + curvature a * DetuningGap.lightGap (W a - m0) * (W a - m0) / √((W a - m0) ^ 2 + 1 / 4) := by
  unfold squaredSpeed; constructor <;> intro h <;> linarith

theorem speed_needs_mass {m0 : ℝ} (h : m0 < W fixedRates) : squaredSpeed fixedRates m0 ≠ 1 := (walk_speed h).ne

end ParticleSubstrate.ElectronAudit
