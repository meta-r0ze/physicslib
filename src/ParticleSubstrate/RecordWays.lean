import ParticleSubstrate.RecordMotion
import ParticleSubstrate.RefreshCost
import E8Transitions.StepCharge
import E8Action.StateIdentification
import PersistenceMechanics.TwoWays

/-!
# Is the spread of the motion the exchange between the walls?

`PersistenceMechanics.TwoWays`: a system with two ways has a spread `1 − mean²`, and for one amplitude this is the square of the coherence. Here the ways are
those of the moving record (`RecordMotion`).

**The velocity comes from the hops.** `slope_counts_hops`: the slope of a hopping rule in the momentum weighs each hop by its distance. `velocity_is_slope`: on the pair
this is `cos κ` on the first wall and `−cos κ` on the second. `wall_hops_both`: but each wall hops to both sides, with amplitudes of one size. So a wall is not a
direction of hops. It has a velocity only at a given momentum.

**On the two-wall record they are one**, up to the lattice. `record_spread`: the mean velocity is the speed, and the spread is `cos² κ · (m/E)²`. The factor `cos² κ` is the mean square
of the velocity. It is one for long waves only.

**By differences.** `path_spread`: a path of ticks has the same kind of spread, from relative steps alone, with no zero. But a path takes its steps by turns.
`TwoWays.by_turns`: such a system has the spread and no coherence. So the reading by differences sees the spread. It does not see the exchange.

**Which is the clock?** They are five things.
* The overlap is `m/E`, fixed in the kept record.
* `wall_current`: the current between the walls is `m` times the turned overlap. In the kept record it is zero.
* `crossing_eq`: if the wall is read at each update, an exchange has the chance `(m/E)² sin²(E τ)`. `crossing_blind`: for short updates this is `m² τ²` at each speed. So a count of
  exchanges does not run slow. If the wall is not read, the record registers nothing (`ModeRecord.mode_tick_registers_nothing`).
* The phase of the execution turns at `E` (`RecordMotion.execution_clock`).
* `own_split`: the phase along the record turns at `m · (m/E)`, and a part `(sin κ − κ cos κ) · lean` that is there only on the lattice.

Only the last one is the overlap, for long waves. `overlap_kept_iff`: to read the overlap keeps the energy only at rest. **No owned operation of the moving record registers it.**

**The root walk is another system, and it holds this one.** `walk_holds_record`: at a fixed detuning `lift` places the pair in the walk, exactly and with no use of the momentum.
`lift_rest`: at rest it is the electron's light mode. But on the walk the detuning changes with the momentum (`walk_axis`).
* `walk_velocity_is_slope`, `walk_square`: so the velocity has a second part, with the mean square `cos² t + b² sin² t`, where `b` is `curvature fixedRates`.
* `walk_mean`: the speed is then a sum of the lean and the overlap. `walk_differs`: at the electron's coin and the momentum `π/2` the spread is more than one, and no overlap is.
-/

noncomputable section
open Matrix Filter Topology
namespace ParticleSubstrate.RecordWays
open E8Action E8Action.Execution.MovingRecord E8Action.ConcreteFermion RecordMotion WilsonRoots FixedWalk
open PersistenceMechanics.UnitaryPillars PersistenceMechanics

/-! ## The velocity, from the hops -/

/-- **A hop counts its distance.** A rule that hops by `d i` with the amplitude `h i` turns a wave of phase `κ` for each site by the factor `Σ h i exp(i κ d i)`.
The slope of this factor is the same sum with each hop weighed by its distance. -/
theorem slope_counts_hops {ι : Type*} (s : Finset ι) (d : ι → ℝ) (h : ι → ℂ) (κ : ℝ) :
    HasDerivAt (fun κ : ℝ => ∑ i ∈ s, h i * Complex.exp ((κ * d i : ℝ) * Complex.I))
      (Complex.I * ∑ i ∈ s, d i * (h i * Complex.exp ((κ * d i : ℝ) * Complex.I))) κ := by
  rw [Finset.mul_sum]
  refine HasDerivAt.fun_sum fun i _ => ?_
  have a : HasDerivAt (fun κ : ℝ => ((κ * d i : ℝ) : ℂ) * Complex.I) ((d i : ℂ) * Complex.I) κ := by
    have := ((hasDerivAt_id' κ).mul_const (d i)).ofReal_comp.mul_const Complex.I
    simpa using this
  refine (a.cexp.const_mul (h i)).congr_deriv ?_
  ring

/-- **A wall is not a direction.** On each wall the moving record hops both ways, with amplitudes of one size. -/
theorem wall_hops_both (κ : ℝ) : (Real.sin κ : ℂ) = (-Complex.I / 2) * Complex.exp (κ * Complex.I) + (Complex.I / 2) * Complex.exp (-κ * Complex.I) ∧
    ‖-Complex.I / 2‖ = ‖Complex.I / 2‖ := by
  constructor
  · rw [Complex.ofReal_sin, Complex.sin]; ring
  · simp

/-- The velocity on the pair: `cos κ` on the first wall and `−cos κ` on the second. -/
def velocity (κ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := generator (Real.cos κ) (-Real.cos κ) 0

/-- It is the slope of the generator. -/
theorem velocity_is_slope (κ m : ℝ) (i j : Fin 2) : HasDerivAt (fun κ => recordGenerator (Real.sin κ) m i j) (velocity κ i j) κ := by
  fin_cases i <;> fin_cases j <;> simp [recordGenerator, velocity, generator]
  · exact_mod_cast (Real.hasDerivAt_sin κ).ofReal_comp
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact_mod_cast ((Real.hasDerivAt_sin κ).ofReal_comp).fun_neg

/-- The mean of a reading. -/
def mean {n : Type*} [Fintype n] (A : Matrix n n ℂ) (v : n → ℂ) : ℝ := (star v ⬝ᵥ A *ᵥ v).re / CommonResponse.nsq v

/-- The spread of a reading. -/
def spread {n : Type*} [Fintype n] (A : Matrix n n ℂ) (v : n → ℂ) : ℝ := mean (A * A) v - mean A v ^ 2

theorem mean_scalar {n : Type*} [Fintype n] [DecidableEq n] (c : ℝ) {v : n → ℂ} (hv : 0 < CommonResponse.nsq v) :
    mean ((c : ℂ) • (1 : Matrix n n ℂ)) v = c := by
  unfold mean
  rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
  exact mul_div_cancel_right₀ _ hv.ne'

theorem velocity_square (κ : ℝ) : velocity κ * velocity κ = ((Real.cos κ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [velocity, generator, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem mean_velocity (κ : ℝ) (v : Fin 2 → ℂ) : mean (velocity κ) v = Real.cos κ * lean v := by
  unfold mean lean velocity
  generalize Real.cos κ = c
  rw [mul_div_assoc']
  congr 1
  simp [generator, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.normSq_apply]
  ring

/-- **The spread of the velocity of the kept record is its wall exchange**, up to `cos² κ`: `cos² κ · (m/E)²`. Its mean is the speed. -/
theorem record_spread (κ : ℝ) {m : ℝ} (hm : m ≠ 0) :
    mean (velocity κ) (lightMode (Real.sin κ) m) = speed κ m ∧
      spread (velocity κ) (lightMode (Real.sin κ) m) = Real.cos κ ^ 2 * joint (lightMode (Real.sin κ) m) ^ 2 ∧
      spread (velocity κ) (lightMode (Real.sin κ) m) = Real.cos κ ^ 2 * (m / energy κ m) ^ 2 := by
  have p := lightMode_nsq_pos (Real.sin κ) m hm
  have o := one_amplitude p
  obtain ⟨-, j, t, -⟩ := record_shares (Real.sin κ) hm
  have a : mean (velocity κ) (lightMode (Real.sin κ) m) = speed κ m := by rw [mean_velocity, speed_is_lean κ hm]
  have b : spread (velocity κ) (lightMode (Real.sin κ) m) = Real.cos κ ^ 2 * joint (lightMode (Real.sin κ) m) ^ 2 := by
    unfold spread
    rw [velocity_square, mean_scalar _ p, mean_velocity]
    rw [t] at o
    linear_combination (-(Real.cos κ ^ 2)) * o
  exact ⟨a, b, by rw [b, j]; rfl⟩

/-! ## The reading by differences -/

/-- **A path of ticks has the same spread, by differences alone.** For `n` spacetime ticks the squares of all relative steps add up to `2 (4 n² − far)`, with `far` the square
of the whole path. No zero is used. -/
theorem path_spread {n : ℕ} (x : Fin n → E8Action.ClockRing.V) (h : ∀ i, x i ∈ E8Transitions.RestTicks.spacetimeTicks) :
    ∑ i, ∑ j, E8Transitions.Space.far (x i - x j) = 2 * (4 * n ^ 2 - E8Transitions.Space.far (∑ i, x i)) := by
  have f : ∀ r ∈ E8Transitions.RestTicks.spacetimeTicks, E8Transitions.Space.far r = 4 := by decide +kernel
  rw [E8Transitions.StepCharge.parting, Finset.sum_congr rfl fun i _ => f _ (h i)]
  simp; ring

/-! ## Five things that could be the clock -/

/-- **The phase along the record.** It is `m` times the overlap, and a part that the lattice adds. -/
theorem own_split (κ : ℝ) {m : ℝ} (hm : m ≠ 0) :
    ownRate κ m = m * joint (lightMode (Real.sin κ) m) + (Real.sin κ - κ * Real.cos κ) * lean (lightMode (Real.sin κ) m) := by
  obtain ⟨-, -, -, e⟩ := record_shares (Real.sin κ) hm
  unfold ownRate
  rw [speed_is_lean κ hm]
  unfold energy
  linear_combination e

/-- **The current between the walls.** For any state the weight of the first wall changes at the rate `m` times the turned overlap. In the kept record it is zero. -/
theorem wall_current (ε : ℝ) {m : ℝ} (hm : m ≠ 0) (v : Fin 2 → ℂ) (hv : 0 < CommonResponse.nsq v) :
    2 * (star (v 0) * (-Complex.I * (recordGenerator ε m *ᵥ v) 0)).re = m * (turned v * CommonResponse.nsq v) ∧
      2 * (star (lightMode ε m 0) * (-Complex.I * (recordGenerator ε m *ᵥ lightMode ε m) 0)).re = 0 := by
  have g (v : Fin 2 → ℂ) (hv : 0 < CommonResponse.nsq v) :
      2 * (star (v 0) * (-Complex.I * (recordGenerator ε m *ᵥ v) 0)).re = m * (turned v * CommonResponse.nsq v) := by
    unfold turned
    rw [div_mul_cancel₀ _ hv.ne']
    simp [recordGenerator, generator, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  refine ⟨g v hv, ?_⟩
  rw [g _ (lightMode_nsq_pos ε m hm), (record_shares ε hm).2.2.1]; ring

/-- The update of the pair in closed form. -/
theorem update_closed (ε : ℝ) {m : ℝ} (hm : m ≠ 0) (τ : ℝ) :
    Execution.ModeRecord.modeUpdate (recordGenerator ε m) τ = (Real.cos (lightEnergy ε m * τ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (Complex.I * (Real.sin (lightEnergy ε m * τ) / lightEnergy ε m : ℝ)) • recordGenerator ε m := by
  have e := lightEnergy_pos ε m hm
  have q := lightEnergy_sq ε m
  have ec : (lightEnergy ε m : ℂ) ≠ 0 := by exact_mod_cast e.ne'
  set G := ((lightEnergy ε m : ℂ)⁻¹) • recordGenerator ε m with hG
  have sq : recordGenerator ε m * recordGenerator ε m = ((lightEnergy ε m : ℂ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have qc : (lightEnergy ε m : ℂ) ^ 2 = ε ^ 2 + m ^ 2 := by exact_mod_cast q
    rw [qc]
    ext i j; fin_cases i <;> fin_cases j <;> simp [recordGenerator, generator, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have G2 : G * G = 1 := by
    rw [hG, smul_mul_smul_comm, sq, smul_smul]
    field_simp
    simp
  have back : recordGenerator ε m = (lightEnergy ε m : ℂ) • G := by rw [hG, smul_smul, mul_inv_cancel₀ ec, one_smul]
  unfold Execution.ModeRecord.modeUpdate
  rw [show (-Complex.I * (τ : ℂ)) • recordGenerator ε m = (Complex.I * ((-(lightEnergy ε m * τ) : ℝ) : ℂ)) • G by
    rw [back, smul_smul]; push_cast; ring_nf, E8Action.NativeObservation.exp_involution G G2]
  unfold LocalUnitary.rotation
  rw [back, smul_smul, Real.cos_neg, Real.sin_neg]
  ext i j
  have bij : recordGenerator ε m i j = lightEnergy ε m * G i j := by
    have := congrFun (congrFun back i) j
    simpa using this
  simp
  field_simp
  linear_combination (-(Complex.I * Complex.sin (lightEnergy ε m * τ))) * bij

/-- The chance that a record found on the first wall is found on the second one update later. -/
def crossing (ε m τ : ℝ) : ℝ := ‖Execution.ModeRecord.modeUpdate (recordGenerator ε m) τ 1 0‖ ^ 2

/-- **The number of exchanges**, if the wall is read at each update: `(m/E)² sin²(E τ)`. -/
theorem crossing_eq (ε : ℝ) {m : ℝ} (hm : m ≠ 0) (τ : ℝ) :
    crossing ε m τ = joint (lightMode ε m) ^ 2 * Real.sin (lightEnergy ε m * τ) ^ 2 := by
  unfold crossing
  rw [update_closed ε hm, (record_shares ε hm).2.1]
  generalize Real.sin (lightEnergy ε m * τ) = c
  simp [recordGenerator, generator, mul_pow, div_pow]
  ring

/-- **For short updates it does not see the motion.** The chance goes as `m² τ²` at every speed. The overlap `m/E` does not come in. -/
theorem crossing_blind (ε : ℝ) {m : ℝ} (hm : m ≠ 0) : Tendsto (fun τ => crossing ε m τ / τ ^ 2) (𝓝[>] 0) (𝓝 (m ^ 2)) := by
  have e := lightEnergy_pos ε m hm
  have s : Tendsto (fun τ => Real.sin (lightEnergy ε m * τ) / τ) (𝓝[>] 0) (𝓝 (lightEnergy ε m)) := by
    have h : HasDerivAt (fun τ => Real.sin (lightEnergy ε m * τ)) (lightEnergy ε m) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (lightEnergy ε m)).sin
    simpa [div_eq_inv_mul] using h.tendsto_slope_zero_right
  have t := (s.pow 2).const_mul ((m / lightEnergy ε m) ^ 2)
  rw [show (m / lightEnergy ε m) ^ 2 * lightEnergy ε m ^ 2 = m ^ 2 by field_simp] at t
  refine t.congr fun τ => ?_
  rw [crossing_eq ε hm, (record_shares ε hm).2.1]; ring

/-- **A reading of the overlap disturbs a record that moves.** It keeps the energy only at rest. -/
theorem overlap_kept_iff (ε m : ℝ) : recordGenerator ε m * generator 0 0 1 = generator 0 0 1 * recordGenerator ε m ↔ ε = 0 := by
  constructor
  · intro h
    have := congrFun (congrFun h 0) 1
    simp [recordGenerator, generator, Matrix.mul_apply, Fin.sum_univ_two] at this
    have r : ε = -ε := by exact_mod_cast this
    linarith
  · rintro rfl
    ext i j; fin_cases i <;> fin_cases j <;> simp [recordGenerator, generator, Matrix.mul_apply, Fin.sum_univ_two]

/-! ## The root walk -/

/-- The pair inside the root walk at the detuning `δ`. `g` is the light gap. -/
def lift (δ : ℝ) (v : Fin 2 → ℂ) : Sites → ℂ :=
  let g : ℂ := DetuningGap.lightGap δ
  Sum.elim ![δ * v 0, 0, g * v 1, 0] ![g * v 0, 0, δ * v 1, 0]

/-- **At a fixed detuning the root walk holds the two-wall record.** The embedding does not depend on the momentum `ε`. -/
theorem walk_holds_record (ε δ : ℝ) (v : Fin 2 → ℂ) :
    DomainWallSpectrum.H (PinAction.spatial (Pi.single 2 ε)) beta gamma δ *ᵥ lift δ v =
      lift δ (recordGenerator ε (DetuningGap.lightGap δ) *ᵥ v) := by
  have r : (DetuningGap.lightGap δ : ℂ) * (DetuningGap.lightGap δ + 1) = δ ^ 2 := by exact_mod_cast DetuningGap.gap_relation δ
  ext x
  rcases x with i | i <;> fin_cases i <;>
    simp [lift, recordGenerator, generator, DomainWallSpectrum.H, PinAction.spatial, alpha, beta, gamma, DomainWallSpectrum.hop,
      DomainWallSpectrum.back, DomainWallSpectrum.plus, DomainWallSpectrum.minus, fromBlocks, Matrix.mulVec, Matrix.vecMul, dotProduct,
      Fin.sum_univ_four, Fin.sum_univ_two, Fintype.sum_sum_type, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.sub_apply] <;> ring_nf
  all_goals try linear_combination (-(v 0)) * r
  all_goals try linear_combination (-(v 1)) * r

/-- At rest it is the electron's light mode (`RefreshCost.evenSpin`). -/
theorem lift_rest (δ : ℝ) : lift δ (fun _ => 1) = RefreshCost.evenSpin (lightMode (1 / 2) δ) := by
  have h : lightEnergy (1/2) δ - 1/2 = DetuningGap.lightGap δ := by
    unfold lightEnergy DetuningGap.lightGap; rw [show (1/2 : ℝ)^2 + δ^2 = δ^2 + 1/4 by ring]
  ext x
  rcases x with i | i <;> fin_cases i <;> simp [lift, RefreshCost.evenSpin, lightMode, ← h]

/-- The detuning at the momentum `t` along an axis. -/
def detune (m0 t : ℝ) : ℝ := W fixedRates - m0 + curvature fixedRates * (Real.cos t - 1)

/-- The walk along the third axis. -/
theorem walk_axis (m0 t : ℝ) : WilsonRoots.hamiltonian fixedRates m0 (Pi.single 2 t) =
    DomainWallSpectrum.H (PinAction.spatial (Pi.single 2 (-Real.sin t))) beta gamma (detune m0 t) := by
  unfold WilsonRoots.hamiltonian kinetic detune
  rw [vector_axis, scalar_axis, fixed_constraints.2.1, one_mul]
  congr 1; ring

/-- The velocity on the walk. The second term is there because the detuning changes with the momentum. -/
def walkVelocity (t : ℝ) : Matrix Sites Sites ℂ :=
  let A : Matrix (Fin 4) (Fin 4) ℂ := (-(Real.cos t) : ℂ) • alpha 2 + (-(curvature fixedRates * Real.sin t : ℝ) : ℂ) • beta
  fromBlocks A 0 0 A

theorem walk_velocity_is_slope (m0 t : ℝ) (i j : Sites) :
    HasDerivAt (fun t => WilsonRoots.hamiltonian fixedRates m0 (Pi.single 2 t) i j) (walkVelocity t i j) t := by
  have c := (Real.hasDerivAt_cos t).ofReal_comp
  have s := (Real.hasDerivAt_sin t).ofReal_comp
  have e : (fun t => WilsonRoots.hamiltonian fixedRates m0 (Pi.single 2 t) i j) = fun t : ℝ =>
      (-(Real.sin t) : ℂ) * (fromBlocks (alpha 2) 0 0 (alpha 2) : Matrix Sites Sites ℂ) i j +
        ((W fixedRates - m0 : ℝ) + (curvature fixedRates : ℂ) * ((Real.cos t : ℂ) - 1)) * (fromBlocks beta 0 0 beta : Matrix Sites Sites ℂ) i j +
        (fromBlocks 0 (DomainWallSpectrum.hop beta gamma) (DomainWallSpectrum.back beta gamma) 0 : Matrix Sites Sites ℂ) i j := by
    funext t
    rw [walk_axis]
    unfold detune
    rcases i with i | i <;> rcases j with j | j <;>
      simp [DomainWallSpectrum.H, PinAction.spatial, Matrix.add_apply, Matrix.smul_apply]
  rw [e]
  have d := ((s.fun_neg.mul_const ((fromBlocks (alpha 2) 0 0 (alpha 2) : Matrix Sites Sites ℂ) i j)).fun_add
    ((((c.sub_const 1).const_mul (curvature fixedRates : ℂ)).const_add ((W fixedRates - m0 : ℝ) : ℂ)).mul_const
      ((fromBlocks beta 0 0 beta : Matrix Sites Sites ℂ) i j))).add_const
        ((fromBlocks 0 (DomainWallSpectrum.hop beta gamma) (DomainWallSpectrum.back beta gamma) 0 : Matrix Sites Sites ℂ) i j)
  refine d.congr_deriv ?_
  unfold walkVelocity
  rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.add_apply, Matrix.smul_apply]

/-- **The square of the velocity is a number, and it is not `cos²`.** -/
theorem walk_square (t : ℝ) : walkVelocity t * walkVelocity t =
    ((Real.cos t ^ 2 + (curvature fixedRates * Real.sin t) ^ 2 : ℝ) : ℂ) • (1 : Matrix Sites Sites ℂ) := by
  unfold walkVelocity
  generalize curvature fixedRates * Real.sin t = b
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, alpha, beta, Matrix.smul_apply] <;> ring

theorem lift_nsq (δ : ℝ) (v : Fin 2 → ℂ) :
    CommonResponse.nsq (lift δ v) = (δ ^ 2 + DetuningGap.lightGap δ ^ 2) * CommonResponse.nsq v := by
  rw [Execution.ModeRecord.nsq_eq, Execution.ModeRecord.nsq_eq]
  simp [lift, Fintype.sum_sum_type, Fin.sum_univ_four, Fin.sum_univ_two, Complex.normSq_mul, Complex.normSq_ofReal]
  ring

/-- The mean velocity in the light state of the walk: the lean, and also a part of the overlap. -/
theorem walk_mean {δ : ℝ} (hδ : δ ≠ 0) (t : ℝ) (v : Fin 2 → ℂ) (hv : 0 < CommonResponse.nsq v) :
    mean (walkVelocity t) (lift δ v) = -Real.cos t * lean v -
      curvature fixedRates * Real.sin t * (2 * δ * DetuningGap.lightGap δ / (δ ^ 2 + DetuningGap.lightGap δ ^ 2)) * joint v := by
  have n : (0 : ℝ) < δ ^ 2 + DetuningGap.lightGap δ ^ 2 := by positivity
  unfold mean
  rw [lift_nsq]
  have top : (star (lift δ v) ⬝ᵥ walkVelocity t *ᵥ lift δ v).re =
      -Real.cos t * (δ ^ 2 + DetuningGap.lightGap δ ^ 2) * (Complex.normSq (v 0) - Complex.normSq (v 1)) -
        curvature fixedRates * Real.sin t * (2 * δ * DetuningGap.lightGap δ) * (2 * (star (v 0) * v 1).re) := by
    unfold walkVelocity
    generalize curvature fixedRates * Real.sin t = b
    generalize Real.cos t = c
    simp [lift, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_four, alpha, beta, Complex.normSq_apply]
    ring
  rw [top]
  unfold lean joint
  field_simp

/-- **On the walk the spread is not the exchange.** At rest both are one. At the electron's coin and the momentum `π/2` the spread is more than one, and the square of the overlap is less than one. -/
theorem walk_differs :
    let δ := detune 1 (Real.pi / 2)
    let v := lightMode (-1) (DetuningGap.lightGap δ)
    WilsonRoots.hamiltonian fixedRates 1 (Pi.single 2 (Real.pi / 2)) *ᵥ lift δ v = (lightEnergy (-1) (DetuningGap.lightGap δ) : ℂ) • lift δ v ∧
      1 < spread (walkVelocity (Real.pi / 2)) (lift δ v) ∧ joint v ^ 2 < 1 := by
  intro δ v
  have w : W fixedRates - 1 = √2 := by have := fixedWilsonPoint_eq; unfold fixedWilsonPoint at this; linarith
  have one : (1.4 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have two : √2 < (1.42 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hδ : δ = (√2 - 1) / 3 := by
    simp only [δ, detune, Real.cos_pi_div_two, w, walk_curvature]; ring
  have d0 : 0 < δ := by rw [hδ]; linarith
  have d1 : δ < 0.15 := by rw [hδ]; linarith
  have g1 : DetuningGap.lightGap δ ≤ δ ^ 2 := (DetuningGap.gap_le δ).2
  have g0 : 0 < DetuningGap.lightGap δ := by
    have r := DetuningGap.gap_relation δ
    rcases (DetuningGap.gap_le δ).1.eq_or_lt with z | z
    · rw [← z] at r; nlinarith
    · exact z
  have gs : DetuningGap.lightGap δ < 0.03 := by nlinarith
  have p := lightMode_nsq_pos (-1) _ g0.ne'
  obtain ⟨l, j, -, -⟩ := record_shares (-1) g0.ne'
  have E1 : 1 ≤ lightEnergy (-1) (DetuningGap.lightGap δ) := by
    unfold lightEnergy; exact Real.one_le_sqrt.2 (by nlinarith [sq_nonneg (DetuningGap.lightGap δ)])
  have j0 : 0 < joint v := by change 0 < joint (lightMode _ _); rw [j]; positivity
  have j1 : joint v < 0.03 := by
    change joint (lightMode _ _) < _; rw [j, div_lt_iff₀ (by linarith)]; nlinarith
  refine ⟨?_, ?_, by nlinarith⟩
  · rw [walk_axis, Real.sin_pi_div_two, walk_holds_record, light_mode]
    ext x; rcases x with i | i <;> fin_cases i <;> simp [lift, δ] <;> ring
  · unfold spread
    have n : 0 < CommonResponse.nsq (lift δ v) := by rw [lift_nsq]; positivity
    rw [walk_square, mean_scalar _ n, walk_mean d0.ne' _ _ p, Real.sin_pi_div_two, Real.cos_pi_div_two]
    set s := 2 * δ * DetuningGap.lightGap δ / (δ ^ 2 + DetuningGap.lightGap δ ^ 2)
    have s0 : 0 ≤ s := by positivity
    have s1 : s ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith [sq_nonneg (δ - DetuningGap.lightGap δ)]
    have b0 : (1.2 : ℝ) < curvature fixedRates := by rw [walk_curvature]; linarith
    have sj : s * joint v < 0.03 := by nlinarith
    have sj0 : 0 ≤ s * joint v := by positivity
    have b2 : (1.44 : ℝ) < curvature fixedRates ^ 2 := by nlinarith
    have : (s * joint v) ^ 2 < 0.001 := by nlinarith
    nlinarith [sq_nonneg (curvature fixedRates)]

end ParticleSubstrate.RecordWays
