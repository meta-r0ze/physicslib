import ParticleSubstrate.RecordWays
import E8Action.RayPersistence
import E8Action.RelativisticPhase

/-!
# A clock is a phase between two kept states

`RecordWays`: no operation of one moving record registers its overlap `m/E`. This module tests another clock, the phase between two kept states.

**One state is no clock.** `phase_unseen`: no reading sees the phase of a whole state. `one_state_still`: so each reading of a kept record is the same at every update.

**Two states of one momentum.**
* `mass_slope`, `mass_reading`: the slope of the energy in the mass is the mean of the wall exchange, and this is `m/E`. `mass_difference`: for two masses the difference of the energies is, exactly,
  the difference of the masses times `(m + m')/(E + E')`.
* `same_everywhere`: the phase between two waves of one momentum is the same at every place. So this clock needs no place. That was the lack of `Redshift`.
* `compare_beats`: the comparison that the repo has (`CommonResponse.linkFlag`) flags the pair with a chance that turns at the rate `E − E'`, and only the difference shows.

**What it costs.**
* `not_kept`: a record that shows such a phase holds two energies. It is not kept on its ray (`RayPersistence`). Its two parts are kept, each on its own.
* `drift`: with one momentum the parts have different speeds, but for `sin κ cos κ = 0`. So parts that have a place move away from each other. `common_speed`: parts of one speed are, for long waves,
  a clock of the same rate `√(1 − u²)`.

**The pair that the root walk has.** At each momentum the walk holds a light and a heavy state (`RecordWays.walk_holds_record`, `heavy_holds_record`).
* `pair_at_rest`: their gaps differ by `1`, for every coin. `pair_rate`: in motion the difference of the energies is `(2g + 1)/(E + E')`, with `g` the light gap at that momentum.
  `pair_slow`: this is below `1`, for every coin. On the exact ordered tick the difference at rest is `1` too, to twelve digits (numerical).
* `pair_hidden`: the two states are at right angles, so a comparison of the whole states sees no beat. `wall_shows`: the weight of one wall does.
* `walk_rate`: for the slope in the coin, the ratio of the rate in motion to the rate at rest is `(g/E)` times the ratio of the slopes of the gap. The second factor is the lattice.

**Premise.** That a record with two energies is prepared, and that its wall is read once in each refresh. Nothing in the execution does this now.
-/

noncomputable section
open Matrix Filter Topology
namespace ParticleSubstrate.RelativeClock
open E8Action E8Action.Execution.MovingRecord E8Action.ConcreteFermion RecordMotion RecordWays WilsonRoots FixedWalk
open PersistenceMechanics.UnitaryPillars

/-! ## One state -/

/-- **No reading sees the phase of a whole state.** -/
theorem phase_unseen {n : Type} [Fintype n] (A : Matrix n n ℂ) (v : n → ℂ) (x : ℝ) :
    mean A (Complex.exp ((x : ℂ) * Complex.I) • v) = mean A v := by
  unfold mean
  rw [Execution.ModeRecord.nsq_phase, mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul,
    Execution.ModeRecord.phase_unit, one_mul]

/-- **A kept record shows the same readings at every update.** -/
theorem one_state_still {n : Type} [Fintype n] [DecidableEq n] (A H : Matrix n n ℂ) (v : n → ℂ) (E τ : ℝ) (hv : H *ᵥ v = (E : ℂ) • v) :
    mean A (Execution.ModeRecord.modeUpdate H τ *ᵥ v) = mean A v := by
  rw [Execution.ModeRecord.modeUpdate_mode H v E τ hv, phase_unseen]

/-! ## Two masses, one momentum -/

/-- **The slope of the energy in the mass is `m/E`.** -/
theorem mass_slope (κ : ℝ) {m : ℝ} (hm : m ≠ 0) : HasDerivAt (fun m => energy κ m) (m / energy κ m) m := by
  have h : HasDerivAt (fun m : ℝ => √(Real.sin κ ^ 2 + m ^ 2)) _ m := ((hasDerivAt_pow 2 m).const_add (Real.sin κ ^ 2)).sqrt (by positivity)
  refine h.congr_deriv ?_
  unfold energy lightEnergy
  push_cast
  field_simp

/-- The slope of the generator in the mass is the exchange of the walls. -/
def exchange : Matrix (Fin 2) (Fin 2) ℂ := generator 0 0 1

theorem exchange_is_slope (ε m : ℝ) (i j : Fin 2) : HasDerivAt (fun m => recordGenerator ε m i j) (exchange i j) m := by
  fin_cases i <;> fin_cases j <;> simp [recordGenerator, exchange, generator]
  · exact hasDerivAt_const _ _
  · exact_mod_cast (hasDerivAt_id' m).ofReal_comp
  · exact_mod_cast (hasDerivAt_id' m).ofReal_comp
  · exact hasDerivAt_const _ _

theorem mean_exchange (v : Fin 2 → ℂ) : mean exchange v = joint v := by
  unfold mean joint exchange
  congr 1
  simp [generator, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- **The slope of the energy is the mean exchange.** -/
theorem mass_reading (κ : ℝ) {m : ℝ} (hm : m ≠ 0) : mean exchange (lightMode (Real.sin κ) m) = m / energy κ m := by
  rw [mean_exchange, (record_shares _ hm).2.1]; rfl

/-- **For two masses it is exact.** -/
theorem mass_difference (κ : ℝ) {m m' : ℝ} (hm : 0 < m) (hm' : 0 < m') :
    energy κ m' - energy κ m = (m' - m) * ((m + m') / (energy κ m + energy κ m')) := by
  have a := energy_pos κ hm.ne'
  have b := energy_pos κ hm'.ne'
  have qa := energy_sq κ m
  have qb := energy_sq κ m'
  field_simp
  linear_combination qb - qa

/-- **The clock runs slow by `m/E`** in the limit of near masses. -/
theorem near_masses (κ : ℝ) {m : ℝ} (hm : m ≠ 0) : Tendsto (fun d => (energy κ (m + d) - energy κ m) / d) (𝓝[≠] 0) (𝓝 (m / energy κ m)) := by
  have := (mass_slope κ hm).tendsto_slope_zero
  simpa [div_eq_inv_mul] using this

/-- **The phase between them is the same at every place.** -/
theorem same_everywhere (ω ω' : ℝ) (k : Fin 3 → ℝ) (x : MaxwellLattice.V4) :
    star (MaxwellLattice.planeWavePhase ω k x) * MaxwellLattice.planeWavePhase ω' k x = Complex.exp (((ω - ω') * x 0 : ℝ) * Complex.I) := by
  have e (ω : ℝ) : MaxwellLattice.planeWavePhase ω k x =
      Complex.exp (((∑ j : Fin 3, k j * x (MaxwellLattice.sp j)) - ω * x 0 : ℝ) * Complex.I) := by
    unfold MaxwellLattice.planeWavePhase; congr 1; push_cast; ring
  rw [e, e, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

/-- The number that the comparison of two real states depends on. -/
def common (v w : Fin 2 → ℂ) : ℝ := (star v ⬝ᵥ w).re

/-- **The comparison shows the difference of the phases.** -/
theorem compare_beats (ε : ℝ) (m m' a b : ℝ) :
    CommonResponse.linkFlag 1 (Complex.exp ((a : ℂ) * Complex.I) • lightMode ε m) (Complex.exp ((b : ℂ) * Complex.I) • lightMode ε m') =
      (CommonResponse.nsq (lightMode ε m) + CommonResponse.nsq (lightMode ε m') -
        2 * common (lightMode ε m) (lightMode ε m') * Real.cos (a - b)) / 4 := by
  have e (a : ℝ) : Complex.exp ((a : ℂ) * Complex.I) = (Real.cos a : ℂ) + (Real.sin a : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I]; push_cast; rfl
  have sa := Real.sin_sq_add_cos_sq a
  have sb := Real.sin_sq_add_cos_sq b
  unfold CommonResponse.linkFlag common
  rw [one_mulVec, e, e, Real.cos_sub, Execution.ModeRecord.nsq_eq, Execution.ModeRecord.nsq_eq, Execution.ModeRecord.nsq_eq]
  generalize Real.cos a = ca at *
  generalize Real.cos b = cb at *
  generalize Real.sin a = na at *
  generalize Real.sin b = nb at *
  congr 1
  simp [Fin.sum_univ_two, lightMode, dotProduct, Complex.normSq_apply]
  linear_combination (m ^ 2 + (lightEnergy ε m - ε) ^ 2) * sa + (m' ^ 2 + (lightEnergy ε m' - ε) ^ 2) * sb

/-- The comparison is never blind for this pair. -/
theorem common_pos (ε : ℝ) {m m' : ℝ} (hm : 0 < m) (hm' : 0 < m') : 0 < common (lightMode ε m) (lightMode ε m') := by
  have g {m : ℝ} (hm : 0 < m) : 0 < lightEnergy ε m - ε := by
    have e := lightEnergy_pos ε m hm.ne'
    have q := lightEnergy_sq ε m
    nlinarith
  have a := g hm
  have b := g hm'
  have : common (lightMode ε m) (lightMode ε m') = m * m' + (lightEnergy ε m - ε) * (lightEnergy ε m' - ε) := by
    simp [common, lightMode, dotProduct, Fin.sum_univ_two]
  rw [this]; positivity

/-- **A record that shows a phase is not kept on its ray.** -/
theorem not_kept (κ : ℝ) {m m' : ℝ} (hm : 0 < m) (hm' : 0 < m') (ne : m ≠ m') (v : Fin 2 → ℂ) (h0 : v 0 ≠ 0) (h1 : v 1 ≠ 0) :
    ¬ RayPersistence.Persists ![energy κ m, energy κ m'] v := by
  intro h
  obtain ⟨E, hE⟩ := (RayPersistence.persists_iff_single_energy _ v (fun e => h0 (congrFun e 0))).1 h
  have a : energy κ m = E := hE 0 h0
  have b : energy κ m' = E := hE 1 h1
  have qa := energy_sq κ m
  have qb := energy_sq κ m'
  rw [a] at qa; rw [b] at qb
  exact ne ((pow_left_inj₀ hm.le hm'.le two_ne_zero).1 (by linarith))

/-- **One momentum, two speeds.** -/
theorem drift (κ : ℝ) {m m' : ℝ} (hm : 0 < m) (hm' : 0 < m') (ne : m ≠ m') : speed κ m = speed κ m' ↔ Real.sin κ * Real.cos κ = 0 := by
  have a := energy_pos κ hm.ne'
  have b := energy_pos κ hm'.ne'
  unfold speed
  constructor
  · intro h
    by_contra c
    rw [div_eq_div_iff a.ne' b.ne'] at h
    have e : energy κ m' = energy κ m := mul_left_cancel₀ c h
    have qa := energy_sq κ m
    have qb := energy_sq κ m'
    rw [e] at qb
    exact ne ((pow_left_inj₀ hm.le hm'.le two_ne_zero).1 (by linarith))
  · intro h; rw [h, zero_div, zero_div]

/-- **One speed.** For long waves the phase between the two, read at the place they share, turns at `√(1 − u²)` times the rate at rest. -/
theorem common_speed (p p' u : ℝ) {m m' : ℝ} (hm : 0 < m) (hm' : 0 < m') (h : E8Transitions.Redshift.speed p m = u)
    (h' : E8Transitions.Redshift.speed p' m' = u) :
    E8Transitions.Redshift.ownRate p m - E8Transitions.Redshift.ownRate p' m' = (m - m') * √(1 - u ^ 2) := by
  have r {p m : ℝ} (hm : 0 < m) (h : E8Transitions.Redshift.speed p m = u) : E8Transitions.Redshift.ownRate p m = m * √(1 - u ^ 2) := by
    have s := E8Transitions.Redshift.own_slow p hm.ne'
    rw [h] at s
    have pos : 0 ≤ E8Transitions.Redshift.ownRate p m := by
      rw [E8Transitions.Redshift.own_rate p hm.ne']; exact div_nonneg (sq_nonneg _) (lightEnergy_pos _ _ hm.ne').le
    rw [← Real.sqrt_sq pos, s, Real.sqrt_mul (sq_nonneg m), Real.sqrt_sq hm.le]
  rw [r hm h, r hm' h']; ring

/-! ## The pair of the root walk -/

/-- The heavy pair inside the root walk. -/
def heavyLift (δ : ℝ) (v : Fin 2 → ℂ) : Sites → ℂ :=
  let G : ℂ := DetuningGap.lightGap δ + 1
  Sum.elim ![δ * v 0, 0, G * v 1, 0] ![-G * v 0, 0, -δ * v 1, 0]

/-- **At each momentum the walk holds a heavy record too.** Its gap is one more. -/
theorem heavy_holds_record (ε δ : ℝ) (v : Fin 2 → ℂ) :
    DomainWallSpectrum.H (PinAction.spatial (Pi.single 2 ε)) beta gamma δ *ᵥ heavyLift δ v =
      heavyLift δ (recordGenerator ε (DetuningGap.lightGap δ + 1) *ᵥ v) := by
  have r : (DetuningGap.lightGap δ : ℂ) * (DetuningGap.lightGap δ + 1) = δ ^ 2 := by exact_mod_cast DetuningGap.gap_relation δ
  ext x
  rcases x with i | i <;> fin_cases i <;>
    simp [heavyLift, recordGenerator, generator, DomainWallSpectrum.H, PinAction.spatial, alpha, beta, gamma, DomainWallSpectrum.hop,
      DomainWallSpectrum.back, DomainWallSpectrum.plus, DomainWallSpectrum.minus, fromBlocks, Matrix.mulVec, Matrix.vecMul, dotProduct,
      Fin.sum_univ_four, Fin.sum_univ_two, Fintype.sum_sum_type, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.sub_apply] <;> ring_nf
  all_goals try linear_combination (-(v 0)) * r
  all_goals try linear_combination (v 1) * r

/-- **At rest the two energies differ by one, for every coin.** -/
theorem pair_at_rest (δ : ℝ) : lightEnergy 0 (DetuningGap.lightGap δ + 1) - lightEnergy 0 (DetuningGap.lightGap δ) = 1 := by
  have g := (DetuningGap.gap_le δ).1
  unfold lightEnergy
  rw [zero_pow two_ne_zero, zero_add, zero_add, Real.sqrt_sq g, Real.sqrt_sq (by linarith)]; ring

/-- **In motion.** -/
theorem pair_rate (ε : ℝ) {δ : ℝ} (h : 0 < DetuningGap.lightGap δ) :
    lightEnergy ε (DetuningGap.lightGap δ + 1) - lightEnergy ε (DetuningGap.lightGap δ) =
      (2 * DetuningGap.lightGap δ + 1) / (lightEnergy ε (DetuningGap.lightGap δ) + lightEnergy ε (DetuningGap.lightGap δ + 1)) := by
  have a := lightEnergy_pos ε _ h.ne'
  have b := lightEnergy_pos ε (DetuningGap.lightGap δ + 1) (by linarith)
  have qa := lightEnergy_sq ε (DetuningGap.lightGap δ)
  have qb := lightEnergy_sq ε (DetuningGap.lightGap δ + 1)
  rw [eq_div_iff (by positivity)]
  linear_combination qb - qa

/-- **This clock runs slow in motion**, for every coin. -/
theorem pair_slow {ε : ℝ} (hε : ε ≠ 0) {δ : ℝ} (h : 0 < DetuningGap.lightGap δ) :
    lightEnergy ε (DetuningGap.lightGap δ + 1) - lightEnergy ε (DetuningGap.lightGap δ) < 1 := by
  have b {m : ℝ} (hm : 0 < m) : m < lightEnergy ε m := by
    unfold lightEnergy
    refine Real.lt_sqrt_of_sq_lt ?_
    have : 0 < ε ^ 2 := by positivity
    linarith
  have x := b h
  have y := b (by linarith : 0 < DetuningGap.lightGap δ + 1)
  rw [pair_rate ε h, div_lt_one (by linarith)]
  linarith

/-- **The two states are at right angles.** -/
theorem pair_hidden (δ : ℝ) (u v : Fin 2 → ℂ) : star (lift δ u) ⬝ᵥ heavyLift δ v = 0 := by
  have r : (DetuningGap.lightGap δ : ℂ) * (DetuningGap.lightGap δ + 1) = δ ^ 2 := by exact_mod_cast DetuningGap.gap_relation δ
  simp [lift, heavyLift, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_four]
  linear_combination ((starRingEnd ℂ) (u 1) * v 1 - (starRingEnd ℂ) (u 0) * v 0) * r

/-- The first wall. -/
def wall : Matrix Sites Sites ℂ := fromBlocks 1 0 0 0

/-- **One wall shows the beat.** The overlap on the first wall is `δ²` times the overlap of the pairs. -/
theorem wall_shows (δ : ℝ) (u v : Fin 2 → ℂ) : star (lift δ u) ⬝ᵥ wall *ᵥ heavyLift δ v = (δ : ℂ) ^ 2 * (star u ⬝ᵥ v) := by
  have r : (DetuningGap.lightGap δ : ℂ) * (DetuningGap.lightGap δ + 1) = δ ^ 2 := by exact_mod_cast DetuningGap.gap_relation δ
  simp [wall, lift, heavyLift, fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_four, Fin.sum_univ_two]
  linear_combination ((starRingEnd ℂ) (u 1) * v 1) * r

/-- **The slope in the coin**, at the momentum where the detuning is `D` and the kinetic part is `ε`. At rest the slope is `δ₀/√(δ₀² + 1/4)`. -/
theorem walk_rate (ε : ℝ) {D : ℝ} (h : 0 < DetuningGap.lightGap D) :
    HasDerivAt (fun D => lightEnergy ε (DetuningGap.lightGap D)) (DetuningGap.lightGap D / lightEnergy ε (DetuningGap.lightGap D) * (D / √(D ^ 2 + 1 / 4))) D := by
  have a := lightEnergy_pos ε _ h.ne'
  have g := gap_deriv D
  have s : HasDerivAt (fun D => √(ε ^ 2 + DetuningGap.lightGap D ^ 2)) _ D := ((g.fun_pow 2).const_add (ε ^ 2)).sqrt (by positivity)
  refine s.congr_deriv ?_
  unfold lightEnergy
  push_cast
  field_simp

end ParticleSubstrate.RelativeClock
