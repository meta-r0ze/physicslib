import E8Transitions.TickSpeeds
import E8Transitions.Redshift
import E8Action.MaxwellLattice
import ParticleSubstrate.ElectronCoin
import ParticleSubstrate.RecordLabels
import ParticleSubstrate.RootFermion
import E8Action.RayPersistence

/-!
# How a maintained record moves, and what its clock is

A moving record in this repo is not a root and not a row of roots. It is a coherent mode of one momentum `κ` (`MovingRecord.lightRecord`, placed on the
sites by `RecordLabels.moving_record_on_sites`). Its energy is `√(sin² κ + m²)`. The speed is the slope of the energy: a reading, not a step.

**Speeds** (exact, for this mode).
* `speed_is_slope`, `speed_le`, `speeds_reached`: the speeds are all numbers up to `√(1 + m²) − m` hops for each unit of time, and no more.
  So they are continuous on a lattice without end, but a heavy record cannot come near the speed one. On a ring the momenta, and so the speeds, are a finite set.

**Clock.**
* `execution_clock`: the execution counts the phase of the mode. It turns at the rate `E`, which is least at rest. So a moving record counts more.
* `own_rate`: the clock of `Redshift` is the phase at a place that moves with the speed. It is `m²/E` for long waves only, with an error of at most `κ⁴/2m`.
* `wave_everywhere`: one mode has the same size everywhere. It has no place. `kept_is_one_wave`: a sum of modes that has a place is not kept.
  So **no execution here has both a kept state and a place to read a clock at.**

**Motion and exchange.** `one_amplitude`: a state on the two walls has three shares, and their squares add up to one, because there is one amplitude and its
norm is kept. `record_shares`: in the kept record these are `ε/E`, `m/E` and `0`. `speed_is_lean`: the first is the speed, up to `cos κ`. So `(ε/E)² + (m/E)² = 1` has
one source: the norm. It is a sum of squares of overlaps. It is not `PersistenceMechanics.CapacityPartitioning`, where the parts add up themselves and may be
less than the whole. The execution still counts `E`. No theorem says that `m/E` is its clock. The kept square of `E8Transitions.StepCharge` does not enter: it is the same at each speed.

**The root walk.** The electron's coin (`ElectronCoin`) is a state of `WilsonRoots.hamiltonian`, not of the Hamiltonian above. There the gap changes with the momentum.
* `walk_speed`: for long waves `E² = gap² + c² k²`, and `c² < 1` for each record with a coin below the Wilson point. `walk_speed_massless`: `c² = 1` with no gap.
* `electron_speed`: at coin `1`, `c² = (1 − 2√2)/9`. It is negative. `electron_not_lowest`: a slow wave has less energy than the state at rest.
  `electron_clock`: at `π/2` it goes against its momentum, and its own phase turns faster than at rest.
* `one_tick`: a tick in which light goes one hop and the electron turns `1/43` needs the gap `1/43`, not the coin `1`. `record_tick`: with the coin `1` and the
  tick `1/43`, a massless record goes `1/43` of a hop for each tick. Both are about the Hamiltonian. `ElectronAudit` finds where the units part, and what the ordered tick does.

**The fine lattice.** `speed_tendsto`: if the gap for each hop goes to zero, the speeds become those of `Redshift`. `RootFermion.charged_energy_uniform` gives the
same for the energy of the walk. So `Redshift.relative_only` is a statement about this limit.
-/

noncomputable section
open Matrix Filter Topology
namespace ParticleSubstrate.RecordMotion
open E8Action E8Action.Execution.MovingRecord WilsonRoots FixedWalk

/-! ## The admitted moving record -/

/-- The energy of the moving record at momentum `κ` (`RecordLabels.moving_record_on_sites`). -/
def energy (κ m : ℝ) : ℝ := lightEnergy (Real.sin κ) m

/-- The rate at which a packet of such waves moves. -/
def speed (κ m : ℝ) : ℝ := Real.sin κ * Real.cos κ / energy κ m

theorem energy_sq (κ m : ℝ) : energy κ m ^ 2 = Real.sin κ ^ 2 + m ^ 2 := lightEnergy_sq _ _

theorem energy_pos (κ : ℝ) {m : ℝ} (hm : m ≠ 0) : 0 < energy κ m := lightEnergy_pos _ _ hm

theorem speed_is_slope (κ : ℝ) {m : ℝ} (hm : m ≠ 0) : HasDerivAt (fun κ => energy κ m) (speed κ m) κ := by
  have h : HasDerivAt (fun κ : ℝ => √(Real.sin κ ^ 2 + m ^ 2)) _ κ :=
    (((Real.hasDerivAt_sin κ).fun_pow 2).add_const (m ^ 2)).sqrt (by positivity)
  refine h.congr_deriv ?_
  unfold speed energy lightEnergy
  push_cast
  field_simp

/-- **The greatest speed.** -/
theorem speed_le (κ : ℝ) {m : ℝ} (hm : 0 < m) : |speed κ m| ≤ √(1 + m ^ 2) - m := by
  have e := energy_pos κ hm.ne'
  have r : √(1 + m ^ 2) ^ 2 = 1 + m ^ 2 := Real.sq_sqrt (by positivity)
  have r0 : m < √(1 + m ^ 2) := Real.lt_sqrt_of_sq_lt (by linarith)
  refine abs_le_of_sq_le_sq ?_ (by linarith)
  rw [speed, div_pow, div_le_iff₀ (by positivity), energy_sq, mul_pow, Real.cos_sq']
  nlinarith [sq_nonneg (Real.sin κ ^ 2 - m * (√(1 + m ^ 2) - m))]

/-- **Every speed up to it occurs.** -/
theorem speeds_reached {m v : ℝ} (hm : 0 < m) (hv : |v| ≤ √(1 + m ^ 2) - m) : ∃ κ, speed κ m = v := by
  have c : Continuous fun κ => speed κ m := by
    unfold speed energy lightEnergy
    exact (Real.continuous_sin.mul Real.continuous_cos).div (by fun_prop) fun κ => (energy_pos κ hm.ne').ne'
  have r : √(1 + m ^ 2) ^ 2 = 1 + m ^ 2 := Real.sq_sqrt (by positivity)
  have r0 : m < √(1 + m ^ 2) := Real.lt_sqrt_of_sq_lt (by linarith)
  set y := m * (√(1 + m ^ 2) - m) with hy
  have y0 : 0 < y := mul_pos hm (by linarith)
  have y1 : y < 1 := by nlinarith
  set κ := Real.arcsin (√y) with hκ
  have s1 : √y ≤ 1 := Real.sqrt_le_one.2 y1.le
  have sk : Real.sin κ = √y := Real.sin_arcsin (by linarith [Real.sqrt_nonneg y]) s1
  have ck : 0 ≤ Real.cos κ := Real.cos_arcsin_nonneg _
  have sq : Real.sin κ ^ 2 = y := by rw [sk, Real.sq_sqrt y0.le]
  have top : speed κ m = √(1 + m ^ 2) - m := by
    have p : 0 ≤ speed κ m := div_nonneg (mul_nonneg (sk ▸ Real.sqrt_nonneg y) ck) (energy_pos κ hm.ne').le
    refine (pow_left_inj₀ p (by linarith) two_ne_zero).1 ?_
    rw [speed, div_pow, div_eq_iff (pow_pos (energy_pos κ hm.ne') 2).ne', energy_sq, mul_pow, Real.cos_sq', sq, hy]
    linear_combination (-(√(1 + m ^ 2) - m) * m) * r
  have bot : speed (-κ) m = -(√(1 + m ^ 2) - m) := by
    rw [← top]; simp [speed, energy, lightEnergy, neg_div]
  obtain ⟨a, b⟩ := abs_le.1 hv
  obtain ⟨x, -, hx⟩ := intermediate_value_uIcc (a := -κ) (b := κ) c.continuousOn
    (show v ∈ Set.uIcc (speed (-κ) m) (speed κ m) by rw [bot, top]; exact Set.mem_uIcc_of_le a b)
  exact ⟨x, hx⟩

/-! ## The clock -/

/-- **What the execution counts.** One tick turns the phase by `E τ`, and `E` is least at rest. -/
theorem execution_clock (κ m τ : ℝ) :
    Execution.ModeRecord.modeUpdate (RecordLabels.movingHamiltonian κ m) τ *ᵥ RecordLabels.pairEmbed (lightMode (Real.sin κ) m) =
        Complex.exp (((-(energy κ m * τ) : ℝ) : ℂ) * Complex.I) • RecordLabels.pairEmbed (lightMode (Real.sin κ) m) ∧
      energy 0 m ≤ energy κ m := by
  refine ⟨Execution.ModeRecord.modeUpdate_mode _ _ _ _ (RecordLabels.moving_record_on_sites κ m), ?_⟩
  unfold energy lightEnergy
  exact Real.sqrt_le_sqrt (by simp; positivity)

/-- The phase for each unit of time at a place that moves with the packet. -/
def ownRate (κ m : ℝ) : ℝ := energy κ m - κ * speed κ m

/-- **It is the clock of `Redshift` only for long waves.** -/
theorem own_rate {κ m : ℝ} (hm : 0 < m) (h0 : 0 ≤ κ) (h1 : κ ≤ 1) :
    m ^ 2 / energy κ m ≤ ownRate κ m ∧ ownRate κ m ≤ m ^ 2 / energy κ m + κ ^ 4 / (2 * m) := by
  have e := energy_pos κ hm.ne'
  have q := energy_sq κ m
  have form : ownRate κ m = m ^ 2 / energy κ m + Real.sin κ * (Real.sin κ - κ * Real.cos κ) / energy κ m := by
    unfold ownRate speed; field_simp; linarith
  have pi := Real.pi_gt_three
  have c0 : 0 < Real.cos κ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have s0 : 0 ≤ Real.sin κ := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
  have s1 : Real.sin κ ≤ κ := Real.sin_le h0
  have t : κ * Real.cos κ ≤ Real.sin κ := by
    have := Real.le_tan h0 (by linarith : κ < Real.pi / 2)
    rwa [Real.tan_eq_sin_div_cos, le_div_iff₀ c0] at this
  have c1 : 1 - κ ^ 2 / 2 ≤ Real.cos κ := Real.one_sub_sq_div_two_le_cos
  have me : m ≤ energy κ m := by
    refine le_of_sq_le_sq ?_ e.le
    rw [q]; nlinarith [sq_nonneg (Real.sin κ)]
  rw [form]
  constructor
  · have : 0 ≤ Real.sin κ * (Real.sin κ - κ * Real.cos κ) / energy κ m := div_nonneg (mul_nonneg s0 (by linarith)) e.le
    linarith
  · have n : Real.sin κ * (Real.sin κ - κ * Real.cos κ) ≤ κ ^ 4 / 2 := by
      have : Real.sin κ - κ * Real.cos κ ≤ κ ^ 3 / 2 := by nlinarith
      calc _ ≤ κ * (κ ^ 3 / 2) := mul_le_mul s1 this (by linarith) h0
        _ = _ := by ring
    have : Real.sin κ * (Real.sin κ - κ * Real.cos κ) / energy κ m ≤ κ ^ 4 / 2 / m :=
      div_le_div₀ (by positivity) n hm me
    rw [div_div] at this
    linarith

/-- **A wave has no place.** Its size is the same everywhere. -/
theorem wave_everywhere (ω : ℝ) (k : Fin 3 → ℝ) (x : MaxwellLattice.V4) : ‖MaxwellLattice.planeWavePhase ω k x‖ = 1 := by
  unfold MaxwellLattice.planeWavePhase
  rw [mul_comm, show ((∑ j : Fin 3, (k j : ℂ) * (x (MaxwellLattice.sp j) : ℂ)) - (ω : ℂ) * (x 0 : ℂ)) =
    (((∑ j : Fin 3, k j * x (MaxwellLattice.sp j)) - ω * x 0 : ℝ) : ℂ) by push_cast; rfl]
  exact Complex.norm_exp_ofReal_mul_I _

/-- **A packet is not kept.** If a sum of moving waves persists, all of them have one `|sin κ|`. -/
theorem kept_is_one_wave {n : Type*} (κ : n → ℝ) (m : ℝ) (v : n → ℂ) (hv : v ≠ 0)
    (h : RayPersistence.Persists (fun i => energy (κ i) m) v) {i j : n} (hi : v i ≠ 0) (hj : v j ≠ 0) :
    |Real.sin (κ i)| = |Real.sin (κ j)| := by
  obtain ⟨E, hE⟩ := (RayPersistence.persists_iff_single_energy _ v hv).1 h
  have a := energy_sq (κ i) m
  have b := energy_sq (κ j) m
  have x : energy (κ i) m = energy (κ j) m := (hE i hi).trans (hE j hj).symm
  rw [x] at a
  exact (sq_eq_sq_iff_abs_eq_abs _ _).1 (by linarith)

/-! ## Motion and exchange share one amplitude -/

/-- The part of the amplitude on the first wall less the part on the second. -/
def lean (v : Fin 2 → ℂ) : ℝ := (Complex.normSq (v 0) - Complex.normSq (v 1)) / CommonResponse.nsq v

/-- The two overlaps of the walls: in step, and a quarter turn apart. -/
def joint (v : Fin 2 → ℂ) : ℝ := 2 * (star (v 0) * v 1).re / CommonResponse.nsq v
def turned (v : Fin 2 → ℂ) : ℝ := 2 * (star (v 0) * v 1).im / CommonResponse.nsq v

/-- **One amplitude, three shares.** Their squares add up to one, for every state of the pair. -/
theorem one_amplitude {v : Fin 2 → ℂ} (hv : 0 < CommonResponse.nsq v) : lean v ^ 2 + joint v ^ 2 + turned v ^ 2 = 1 := by
  have n := Execution.ModeRecord.nsq_eq v
  rw [Fin.sum_univ_two] at n
  unfold lean joint turned
  rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hv.ne'), n]
  simp only [Complex.normSq_apply, Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- **The kept record.** The lean is `ε/E`, the overlap is `m/E`, and the walls are in step. The energy is the sum of `ε` times the one and `m` times the other. -/
theorem record_shares (ε : ℝ) {m : ℝ} (hm : m ≠ 0) : lean (lightMode ε m) = ε / lightEnergy ε m ∧
    joint (lightMode ε m) = m / lightEnergy ε m ∧ turned (lightMode ε m) = 0 ∧
    lightEnergy ε m = ε * lean (lightMode ε m) + m * joint (lightMode ε m) := by
  have e := lightEnergy_pos ε m hm
  have q := lightEnergy_sq ε m
  have n := Execution.ModeRecord.nsq_eq (lightMode ε m)
  have p := lightMode_nsq_pos ε m hm
  have a : Complex.normSq (lightMode ε m 0) = m ^ 2 := by simp [lightMode, sq]
  have b : Complex.normSq (lightMode ε m 1) = (lightEnergy ε m - ε) ^ 2 := by
    rw [show lightMode ε m 1 = ((lightEnergy ε m - ε : ℝ) : ℂ) by simp [lightMode], Complex.normSq_ofReal]; ring
  have c : star (lightMode ε m 0) * lightMode ε m 1 = ((m * (lightEnergy ε m - ε) : ℝ) : ℂ) := by simp [lightMode]
  rw [Fin.sum_univ_two, a, b] at n
  have l : lean (lightMode ε m) = ε / lightEnergy ε m := by
    unfold lean
    rw [a, b, div_eq_div_iff p.ne' e.ne', n]
    linear_combination (-(lightEnergy ε m - ε)) * q
  have j : joint (lightMode ε m) = m / lightEnergy ε m := by
    unfold joint
    rw [c, Complex.ofReal_re, div_eq_div_iff p.ne' e.ne', n]
    linear_combination m * q
  refine ⟨l, j, by unfold turned; rw [c, Complex.ofReal_im]; simp, ?_⟩
  rw [l, j]; field_simp; linarith

/-- **The speed is the lean**, up to `cos κ`. -/
theorem speed_is_lean (κ : ℝ) {m : ℝ} (hm : m ≠ 0) : speed κ m = Real.cos κ * lean (lightMode (Real.sin κ) m) := by
  rw [(record_shares _ hm).1]; unfold speed energy; ring

/-! ## The limit of a fine lattice -/

/-- **The speed of `Redshift` is a limit.** Hold the momentum `p` and the mass `μ` and let the lattice step `a` go to zero. -/
theorem speed_tendsto (p : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun a => speed (a * p) (a * μ)) (𝓝[>] 0) (𝓝 (E8Transitions.Redshift.speed p μ)) := by
  have s : Tendsto (fun a => Real.sin (a * p) / a) (𝓝[>] 0) (𝓝 p) := by
    have h : HasDerivAt (fun a => Real.sin (a * p)) p 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).mul_const p).sin
    have := h.tendsto_slope_zero_right
    simpa [div_eq_inv_mul] using this
  have c : Tendsto (fun a => Real.cos (a * p)) (𝓝[>] 0) (𝓝 1) := by
    have : Continuous fun a : ℝ => Real.cos (a * p) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have g : Tendsto (fun a => Real.sin (a * p) / a * Real.cos (a * p) / √((Real.sin (a * p) / a) ^ 2 + μ ^ 2)) (𝓝[>] 0)
      (𝓝 (p * 1 / √(p ^ 2 + μ ^ 2))) :=
    (s.mul c).div (((s.pow 2).add_const _).sqrt) (Real.sqrt_pos.2 (by positivity)).ne'
  rw [mul_one] at g
  refine g.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have ha : 0 < a := ha
  have r : lightEnergy (Real.sin (a * p)) (a * μ) = a * √((Real.sin (a * p) / a) ^ 2 + μ ^ 2) := by
    unfold lightEnergy
    rw [show Real.sin (a * p) ^ 2 + (a * μ) ^ 2 = a ^ 2 * ((Real.sin (a * p) / a) ^ 2 + μ ^ 2) by field_simp,
      Real.sqrt_mul (by positivity), Real.sqrt_sq ha.le]
  unfold speed energy
  rw [r]
  have : 0 < √((Real.sin (a * p) / a) ^ 2 + μ ^ 2) := Real.sqrt_pos.2 (by positivity)
  field_simp

/-! ## The root walk -/

theorem walk_curvature : curvature fixedRates = (1 + 2 * √2) / 3 := by
  simp [curvature, fixedRates]; ring

/-- **A massive record on the walk does not share the speed of light.** For long waves `E² = gap² + c² k²`, and `c² < 1` below the Wilson point. -/
theorem walk_speed {m0 : ℝ} (h : m0 < W fixedRates) : squaredSpeed fixedRates m0 < 1 := by
  have d : 0 < W fixedRates - m0 := by linarith
  have v := fixed_constraints.2.1
  have g : 0 < DetuningGap.lightGap (W fixedRates - m0) := by
    have r := DetuningGap.gap_relation (W fixedRates - m0)
    have := (DetuningGap.gap_le (W fixedRates - m0)).1
    rcases this.eq_or_lt with z | z
    · rw [← z] at r; nlinarith
    · exact z
  have c : 0 < curvature fixedRates := by rw [walk_curvature]; positivity
  unfold squaredSpeed
  rw [v]
  have : 0 < curvature fixedRates * DetuningGap.lightGap (W fixedRates - m0) * (W fixedRates - m0) /
    √((W fixedRates - m0) ^ 2 + 1 / 4) := by positivity
  linarith

/-- At the Wilson point the record has no gap, and the speed is one. -/
theorem walk_speed_massless : squaredSpeed fixedRates (W fixedRates) = 1 := by
  simp [squaredSpeed, fixed_constraints.2.1]

/-- **The electron's state has a negative coefficient.** -/
theorem electron_speed : squaredSpeed fixedRates 1 = (1 - 2 * √2) / 9 ∧ squaredSpeed fixedRates 1 < 0 := by
  have w : W fixedRates - 1 = √2 := by have := fixedWilsonPoint_eq; unfold fixedWilsonPoint at this; linarith
  have g : DetuningGap.lightGap (√2) = 1 := (ElectronCoin.gap_one_iff _).2 (Real.sq_sqrt (by norm_num))
  have two : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have r : √(√2 ^ 2 + 1 / 4) = 3 / 2 := by
    rw [two, show (2 : ℝ) + 1 / 4 = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have e : squaredSpeed fixedRates 1 = (1 - 2 * √2) / 9 := by
    unfold squaredSpeed
    rw [w, g, r, fixed_constraints.2.1, walk_curvature]
    linear_combination (-(4 / 9) : ℝ) * two
  refine ⟨e, ?_⟩
  rw [e]
  have : (1 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  linarith

/-- The square of the light energy along an axis (`WilsonRoots.energy_branches`). -/
def walkSq (m0 : ℝ) (j : Fin 3) (t : ℝ) : ℝ :=
  (∑ i, vector fixedRates (Pi.single j t) i ^ 2) + DetuningGap.lightGap (scalar fixedRates (Pi.single j t) - m0) ^ 2

/-- **So the electron's state is not the lowest of its branch.** A slow wave of the same coin has less energy than the state at rest. -/
theorem electron_not_lowest (j : Fin 3) : walkSq 1 j 0 = 1 ∧ ∃ T > 0, ∀ t, 0 < t → t < T → walkSq 1 j t < 1 := by
  have w : W fixedRates - 1 = √2 := by have := fixedWilsonPoint_eq; unfold fixedWilsonPoint at this; linarith
  have g : DetuningGap.lightGap (√2) = 1 := (ElectronCoin.gap_one_iff _).2 (Real.sq_sqrt (by norm_num))
  constructor
  · unfold walkSq
    rw [axis_light_formula]; simp [w, g]
  · obtain ⟨-, neg⟩ := electron_speed
    set c := squaredSpeed fixedRates 1
    obtain ⟨C, C0, hC⟩ : ∃ C, 0 ≤ C ∧ ∀ t, |walkSq 1 j t - (1 ^ 2 + c * t ^ 2)| ≤ C * t ^ 4 := by
      have h := axis_massive_error fixedRates 1 j
      simp only [w, g] at h
      exact ⟨_, by positivity, h⟩
    refine ⟨√(-c / (C + 1)), Real.sqrt_pos.2 (div_pos (by linarith) (by linarith)), fun t h0 h1 => ?_⟩
    have q : t ^ 2 * (C + 1) < -c := by
      have := (Real.lt_sqrt h0.le).1 h1
      rwa [lt_div_iff₀ (by linarith)] at this
    have t2 : 0 < t ^ 2 := by positivity
    have := (abs_le.1 (hC t)).2
    nlinarith [mul_lt_mul_of_pos_right q t2, mul_pos t2 t2]

theorem gap_deriv (δ : ℝ) : HasDerivAt DetuningGap.lightGap (δ / √(δ ^ 2 + 1 / 4)) δ := by
  have h : HasDerivAt (fun δ : ℝ => √(δ ^ 2 + 1 / 4) - 1 / 2) _ δ :=
    (((hasDerivAt_pow 2 δ).add_const (1 / 4 : ℝ)).sqrt (by positivity)).sub_const _
  refine h.congr_deriv ?_
  push_cast
  field_simp

/-- **The electron's state runs fast when it moves.** At the momentum `π/2` along an axis its speed points against its momentum, and the phase read in
its own place turns faster than at rest, where it turns at the rate `1`. In `Redshift` it always turns slower. -/
theorem electron_clock (j : Fin 3) : ∃ v < 0, HasDerivAt (fun t => √(walkSq 1 j t)) v (Real.pi / 2) ∧
    1 < √(walkSq 1 j (Real.pi / 2)) - Real.pi / 2 * v := by
  have w : W fixedRates - 1 = √2 := by have := fixedWilsonPoint_eq; unfold fixedWilsonPoint at this; linarith
  have form : (fun t => √(walkSq 1 j t)) =
      fun t => √(Real.sin t ^ 2 + DetuningGap.lightGap (√2 + curvature fixedRates * (Real.cos t - 1)) ^ 2) := by
    funext t; unfold walkSq; rw [axis_light_formula, w, fixed_constraints.2.1, one_mul]
  have form1 := congrFun form (Real.pi / 2)
  simp only [Real.sin_pi_div_two, Real.cos_pi_div_two] at form1
  set D := √2 + curvature fixedRates * (0 - 1) with hD
  have one : (1 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have D0 : 0 < D := by rw [hD, walk_curvature]; linarith
  have b0 : 0 < curvature fixedRates := by rw [walk_curvature]; positivity
  have g0 : 0 < DetuningGap.lightGap D := by
    have r := DetuningGap.gap_relation D
    rcases (DetuningGap.gap_le D).1.eq_or_lt with z | z
    · rw [← z] at r; nlinarith
    · exact z
  have inner : HasDerivAt (fun t => √2 + curvature fixedRates * (Real.cos t - 1)) (-curvature fixedRates) (Real.pi / 2) := by
    have := (((Real.hasDerivAt_cos (Real.pi / 2)).sub_const 1).const_mul (curvature fixedRates)).const_add (√2)
    simpa using this
  have gd : HasDerivAt (fun t => DetuningGap.lightGap (√2 + curvature fixedRates * (Real.cos t - 1)))
      (D / √(D ^ 2 + 1 / 4) * -curvature fixedRates) (Real.pi / 2) := by
    have := gap_deriv D
    refine HasDerivAt.comp (Real.pi / 2) (h₂ := DetuningGap.lightGap) ?_ inner
    simpa [hD] using this
  have all := (((Real.hasDerivAt_sin (Real.pi / 2)).fun_pow 2).fun_add (gd.fun_pow 2)).sqrt (by
    simp only [Real.sin_pi_div_two]; positivity)
  rw [← form] at all
  refine ⟨_, ?_, all, ?_⟩
  all_goals
    simp only [Real.sin_pi_div_two, Real.cos_pi_div_two]
    rw [← hD]
  · refine div_neg_of_neg_of_pos ?_ (by positivity)
    have : 0 < DetuningGap.lightGap D * (D / √(D ^ 2 + 1 / 4) * curvature fixedRates) := by positivity
    push_cast
    nlinarith
  · have e : 1 ≤ √(walkSq 1 j (Real.pi / 2)) := by
      rw [form1]; exact Real.one_le_sqrt.2 (by nlinarith [sq_nonneg (DetuningGap.lightGap D)])
    have n : (2 * (1 : ℝ) ^ (2 - 1) * 0 + 2 * DetuningGap.lightGap D ^ (2 - 1) * (D / √(D ^ 2 + 1 / 4) * -curvature fixedRates)) /
        (2 * √(1 ^ 2 + DetuningGap.lightGap D ^ 2)) < 0 := by
      refine div_neg_of_neg_of_pos ?_ (by positivity)
      have : 0 < DetuningGap.lightGap D * (D / √(D ^ 2 + 1 / 4) * curvature fixedRates) := by positivity
      norm_num
      nlinarith
    have := mul_neg_of_pos_of_neg (by positivity : 0 < Real.pi / 2) n
    push_cast at this ⊢
    linarith

/-- **One tick cannot serve the coin and the speed of light.** Let a tick last `τ`. A massless record goes one hop for each tick, as light does, and a
record of the electron's mass turns `1/43` for each tick, only if `τ = 1` and the gap is `1/43`. The coin `1` has the gap `1`. -/
theorem one_tick {τ m0 : ℝ} (light : τ * velocity fixedRates = 1) (phase : τ * DetuningGap.lightGap (W fixedRates - m0) = 1 / 43) :
    τ = 1 ∧ (W fixedRates - m0) ^ 2 = 44 / 43 ^ 2 ∧ m0 ≠ 1 := by
  rw [fixed_constraints.2.1, mul_one] at light
  subst light
  rw [one_mul] at phase
  have r := DetuningGap.gap_relation (W fixedRates - m0)
  rw [phase] at r
  refine ⟨rfl, by rw [← r]; norm_num, ?_⟩
  rintro rfl
  have g := (ElectronCoin.unit_gap_iff 1).2 (Or.inl rfl)
  unfold fixedWilsonPoint at g
  rw [g] at phase
  norm_num at phase

/-- With the record tick `1/43` the coin gives the right phase, and then a massless record goes `1/43` of a hop for each tick. -/
theorem record_tick : E8Substrate.ClockScale.recordTick.electronUnits * DetuningGap.lightGap (W fixedRates - 1) = 1 / 43 ∧
    E8Substrate.ClockScale.recordTick.electronUnits * velocity fixedRates = 1 / 43 := by
  have g := (ElectronCoin.unit_gap_iff 1).2 (Or.inl rfl)
  unfold fixedWilsonPoint at g
  have k : E8Substrate.ClockScale.recordTick.electronUnits = 1 / 43 := by
    have : E8Substrate.ClockScale.recordTick.electronUnits = 1 / (E8Substrate.E8Values.Delta : ℝ) := rfl
    rw [this, E8Substrate.E8Values.Delta_eq]; norm_num
  rw [g, k, fixed_constraints.2.1]; norm_num

end ParticleSubstrate.RecordMotion
