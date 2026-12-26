import E8Transitions.TwoAccounts
import E8Action.Execution.MovingRecord
import E8Action.MaxwellLattice

/-!
# The shift of a signal between two records

Two nodes go through space on paths with fixed steps. One sends fronts at equal steps of its own clock. The other compares their arrivals
with its own clock. No substance, no factor `a` and no known law of the shift is put in.

**What is exact.** `arrivals`, `family` to `echo_law` and `tick_law` are exact for paths. `tick_arrivals` is exact for words of ticks on E8.
No theorem says that a maintained record follows such a path. `packet_speed` to `own_slow`, `front`, `stretch_eq` and `relative_only` use `E² = p² + m²` for every `p`. For the records in this
repo that holds for long waves only (`ParticleSubstrate.RecordMotion`), and not for the electron's coin. `TickSpeeds`: with one root for each node the ratio is `1/2`, `1`
or `2`.

**Which clock.** A record that is a mode has two things that count (`ModeRecord`): its ticks and its phase.
* The ticks are the same for every node, whatever its step (`TickCount.ticks`, `ClockRing.walk_reading`).
* `packet_speed`: the place of a record moves at `dE/dp`. `phase_at_place`, `own_rate`: the phase read there turns at `m²/E` for each tick, not at `E`.
  `own_slow`: so a moving record counts less, by `√(1 − u²)`. This follows from the energy `√(p² + m²)`, which is an input here.
  The mode itself counts `E`. The phase at a moving place needs a record that has a place, and a kept mode has none.

**Two fronts.** `front`: a front of a source-free wave goes one step for each tick. `arrivals`: so the ticks between two arrivals are
`(1 − u)/(1 − v)` times the ticks between the emissions. `tick_arrivals`: the same on E8, exact, with a tick as the message.

**The measured ratio** `stretch` is that factor times the ratio of the two clocks.
* `relative_only`: its square is `(1 + w)/(1 − w)`, with `w` the relative speed. Each of the two parts depends on who rests. The product does not.
* `tick_clock_sees_rest`: with tick counts as clocks, it does depend on who rests: `4/3` or `3/2` for one relative step.
* `in_step_none`: records in step have no shift at any distance. So a shift alone fixes no distance.

**A family from one start.** Then it does.
* `family`, `no_drift`, `intervals`: each pair has one ratio `K` for all time. Every duration is stretched by the same `K`.
* `echo_law`: the distance by echo is `(1 − 1/K²)/2` of the receiver's time. No constant is free but that time.
* `tick_law`: with tick counts as clocks, and a receiver at rest, it is `1 − 1/K`, and `K` stays below `2`.
* `as_stretch`: `Waves` with a kept step label gives the same `K`, if the factor is own time (`TwoAccounts.own_clocks`). So the shift does not
  tell motion from stretch.

**Premises.** (1) A front goes at one fixed speed, taken here as one hop for each tick. On the links it is `1/√3` of a hop on long waves (`LinkShift.light_pace`), so read each speed here as a part of that of light. With the law of the links and of matter on E8, `LinkShift.link_shift` gives the same shift up to a part `μ²/3` of its second term. The E8 result
`tick_arrivals` does not need it, but there the message is a tick. (2) The place of a record is where its phase is stationary in `p`, and the fixed step
of a node is that speed. This needs a packet, and a packet is not kept. (3) A spectral line follows the phase of its record. (4) Light and records share one
speed. On the root walk this fails for each record with a gap. (5) Nodes keep their
steps. For the family: one start.
-/

noncomputable section
open Matrix Filter Topology
namespace E8Transitions.Redshift
open E8Substrate E8Substrate.Lattices E8Substrate.E8Unique E8Action.ClockRing TickCount Space
open E8Action.Execution.MovingRecord (lightEnergy lightEnergy_pos lightEnergy_sq)

/-! ## The clock of a maintained record -/

/-- The rate at which the place of the record moves. -/
def speed (p m : ℝ) : ℝ := p / lightEnergy p m

/-- **The place of a record moves at `dE/dp`.** -/
theorem packet_speed (p : ℝ) {m : ℝ} (hm : m ≠ 0) : HasDerivAt (fun p => lightEnergy p m) (speed p m) p := by
  have h : HasDerivAt (fun p : ℝ => √(p ^ 2 + m ^ 2)) _ p := ((hasDerivAt_pow 2 p).add_const (m ^ 2)).sqrt (by positivity)
  refine h.congr_deriv ?_
  unfold speed lightEnergy
  push_cast
  field_simp

/-- The phase for each tick, read where the record is: `E − p dE/dp`. -/
def ownRate (p m : ℝ) : ℝ := lightEnergy p m - p * speed p m

theorem own_rate (p : ℝ) {m : ℝ} (hm : m ≠ 0) : ownRate p m = m ^ 2 / lightEnergy p m := by
  have h := lightEnergy_pos p m hm
  have s := lightEnergy_sq p m
  unfold ownRate speed
  field_simp
  linarith

/-- **A moving record counts less phase for each tick.** -/
theorem own_slow (p : ℝ) {m : ℝ} (hm : m ≠ 0) : ownRate p m ^ 2 = m ^ 2 * (1 - speed p m ^ 2) := by
  have h := lightEnergy_pos p m hm
  have s := lightEnergy_sq p m
  rw [own_rate p hm]
  unfold speed
  field_simp
  linarith

/-- **The clock is the phase of the wave at the place of the record.** At a place that stays, the same wave turns at the rate `E`. -/
theorem phase_at_place (p m t : ℝ) :
    E8Action.MaxwellLattice.planeWavePhase (lightEnergy p m) ![p, 0, 0] ![t, speed p m * t, 0, 0] =
        Complex.exp (Complex.I * -(ownRate p m * t : ℝ)) ∧
      E8Action.MaxwellLattice.planeWavePhase (lightEnergy p m) ![p, 0, 0] ![t, 0, 0, 0] = Complex.exp (Complex.I * -(lightEnergy p m * t : ℝ)) := by
  unfold E8Action.MaxwellLattice.planeWavePhase ownRate
  constructor <;> (congr 1; simp [Fin.sum_univ_three, E8Action.MaxwellLattice.sp]; try ring)

/-! ## Two wavefronts -/

/-- **A front of a source-free wave goes one step for each tick.** -/
theorem front (ω k t x d : ℝ) (h : ω = k) :
    E8Action.MaxwellLattice.planeWavePhase ω ![k, 0, 0] ![t + d, x + d, 0, 0] =
      E8Action.MaxwellLattice.planeWavePhase ω ![k, 0, 0] ![t, x, 0, 0] := by
  subst h
  unfold E8Action.MaxwellLattice.planeWavePhase
  congr 1
  simp [Fin.sum_univ_three, E8Action.MaxwellLattice.sp]
  ring

/-- **The time between arrivals.** The emitter is at `u n`, the receiver at `d + v N`. -/
theorem arrivals {u v d n n' N N' : ℝ} (hv : v ≠ 1) (h : d + v * N - u * n = N - n) (h' : d + v * N' - u * n' = N' - n') :
    N' - N = (1 - u) / (1 - v) * (n' - n) := by
  have : 1 - v ≠ 0 := sub_ne_zero.2 hv.symm
  field_simp
  linarith

/-- **The same on E8, with no limit.** The emitter repeats the word `U` of `P` ticks, the receiver the word `W` of `Q` ticks, the message the tick `r`. -/
theorem tick_arrivals {x y r U W : V} {u w P Q j j' l l' M M' : ℤ} (moves : place r ≠ 0) (cr : pairing r count = 1)
    (cU : pairing U count = P) (cW : pairing W count = Q) (sU : place U = u • place r) (sW : place W = w • place r)
    (t : pairing (x + j • U + M • r) count = pairing (y + l • W) count) (s : place (x + j • U + M • r) = place (y + l • W))
    (t' : pairing (x + j' • U + M' • r) count = pairing (y + l' • W) count)
    (s' : place (x + j' • U + M' • r) = place (y + l' • W)) :
    (l' - l) * (Q - w) = (j' - j) * (P - u) := by
  have z (n : ℤ) (a : V) : pairing (n • a) count = n * pairing a count := B_smul_left _ _ _
  have pz (n : ℤ) (a : V) : place (n • a) = n • place a := funext fun i => B_smul_left n a _
  simp only [pair_add_left, z, cr, cU, cW] at t t'
  obtain ⟨i, hi⟩ := Function.ne_iff.1 moves
  have a := congrFun s i
  have a' := congrFun s' i
  simp only [place_add, pz, sU, sW, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at a a'
  have e : ((j' - j) * u + (M' - M) - (l' - l) * w) * place r i = 0 := by linear_combination a' - a
  have := (mul_eq_zero.1 e).resolve_right hi
  linear_combination this - t' + t

/-- **The tick clock sees more than the relative motion.** One node rests, one goes one hop in three ticks. If the emitter moves, two arrivals
are `4/3` as far apart as the emissions. If the receiver moves, `3/2`. -/
theorem tick_clock_sees_rest : ∃ r ∈ RestTicks.spacetimeTicks, ∃ s ∈ RestTicks.spacetimeTicks, r + s = RestTicks.rest ∧ place s = -place r ∧
    place r ≠ 0 ∧ pairing (RestTicks.rest + r) count = 3 ∧ pairing (RestTicks.rest + s) count = 3 ∧
    place (RestTicks.rest + r) = place r ∧ place (RestTicks.rest + s) = -place r ∧
    (1 - (-1 / 3 : ℚ)) / (1 - 0) = 4 / 3 ∧ (1 - 0) / (1 - (1 / 3 : ℚ)) = 3 / 2 := by
  have w : ∃ r ∈ RestTicks.spacetimeTicks, ∃ s ∈ RestTicks.spacetimeTicks, r + s = RestTicks.rest ∧ place s = -place r ∧
    place r ≠ 0 ∧ pairing (RestTicks.rest + r) count = 3 ∧ pairing (RestTicks.rest + s) count = 3 ∧
    place (RestTicks.rest + r) = place r ∧ place (RestTicks.rest + s) = -place r := by decide +kernel
  obtain ⟨r, hr, s, hs, a, b, c, d, e, f, g⟩ := w
  exact ⟨r, hr, s, hs, a, b, c, d, e, f, g, by norm_num, by norm_num⟩

/-! ## The measured ratio -/

/-- Own time between two arrivals, for one unit of own time between two emissions. Own time is own phase over the phase rate at rest. -/
def stretch (p q m m' : ℝ) : ℝ := (1 - speed p m) / (1 - speed q m') * (ownRate q m' / m') / (ownRate p m / m)

theorem speed_lt (p : ℝ) {m : ℝ} (hm : m ≠ 0) : speed p m < 1 ∧ -1 < speed p m := by
  have h := lightEnergy_pos p m hm
  have s := lightEnergy_sq p m
  have : 0 < m ^ 2 := by positivity
  constructor
  · rw [speed, div_lt_one h]; nlinarith
  · rw [speed, lt_div_iff₀ h]; nlinarith

theorem stretch_eq (p q : ℝ) {m m' : ℝ} (hm : 0 < m) (hm' : 0 < m') :
    stretch p q m m' = (lightEnergy p m - p) * (lightEnergy q m' + q) / (m * m') := by
  have a := lightEnergy_pos p m hm.ne'
  have b := lightEnergy_pos q m' hm'.ne'
  have sb := lightEnergy_sq q m'
  have c : lightEnergy q m' - q ≠ 0 := by
    have := (speed_lt q hm'.ne').1
    rw [speed, div_lt_one b] at this; linarith
  unfold stretch
  rw [own_rate p hm.ne', own_rate q hm'.ne']
  unfold speed
  have e : (1 - p / lightEnergy p m) / (1 - q / lightEnergy q m') =
      (lightEnergy p m - p) * lightEnergy q m' / ((lightEnergy q m' - q) * lightEnergy p m) := by field_simp
  rw [e]
  field_simp
  linear_combination -(lightEnergy p m - p) * sb

/-- **Only the relative motion counts.** `w` is the relative speed `(v − u)/(1 − u v)`. -/
theorem relative_only (p q : ℝ) {m m' : ℝ} (hm : 0 < m) (hm' : 0 < m') :
    let w := (speed q m' - speed p m) / (1 - speed p m * speed q m')
    0 < stretch p q m m' ∧ stretch p q m m' ^ 2 = (1 + w) / (1 - w) := by
  intro w
  obtain ⟨u1, u2⟩ := speed_lt p hm.ne'
  obtain ⟨v1, v2⟩ := speed_lt q hm'.ne'
  have a := own_slow p hm.ne'
  have b := own_slow q hm'.ne'
  have oa : 0 < ownRate p m := by rw [own_rate p hm.ne']; exact div_pos (by positivity) (lightEnergy_pos _ _ hm.ne')
  have ob : 0 < ownRate q m' := by rw [own_rate q hm'.ne']; exact div_pos (by positivity) (lightEnergy_pos _ _ hm'.ne')
  have c1 : 0 < 1 - speed p m := by linarith
  have c2 : 0 < 1 - speed q m' := by linarith
  have c3 : 0 < 1 + speed p m := by linarith
  have c4 : 0 < 1 + speed q m' := by linarith
  have c5 : 0 < 1 - speed p m * speed q m' := by nlinarith
  refine ⟨by unfold stretch; positivity, ?_⟩
  have c6 := c5.ne'
  have e1 : 1 + w = (1 - speed p m) * (1 + speed q m') / (1 - speed p m * speed q m') := by
    simp only [w]; rw [eq_div_iff c6, add_mul, div_mul_cancel₀ _ c6]; ring
  have e2 : 1 - w = (1 + speed p m) * (1 - speed q m') / (1 - speed p m * speed q m') := by
    simp only [w]; rw [eq_div_iff c6, sub_mul, div_mul_cancel₀ _ c6]; ring
  rw [e1, e2]
  unfold stretch
  simp only [div_pow, mul_pow]
  rw [a, b]
  have f1 : 1 - speed p m ^ 2 = (1 - speed p m) * (1 + speed p m) := by ring
  have f2 : 1 - speed q m' ^ 2 = (1 - speed q m') * (1 + speed q m') := by ring
  rw [f1, f2]
  field_simp

/-- In step there is no shift, at any distance. -/
theorem in_step_none (p : ℝ) {m : ℝ} (hm : 0 < m) : stretch p p m m = 1 := by
  rw [stretch_eq p p hm hm]
  have := lightEnergy_sq p m
  field_simp
  linarith

/-! ## A family from one start -/

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Own time from the common start, for a node with the step `v` in space. -/
def ownTime (v : E3) (T : ℝ) : ℝ := T * √(1 - ‖v‖ ^ 2)

/-- A front that leaves the node `u` at the tick `T` meets the node `v` at the tick `T'`. -/
def Meets (u v : E3) (T T' : ℝ) : Prop := ‖T' • v - T • u‖ = T' - T

theorem own_sq {v : E3} (hv : ‖v‖ < 1) (T : ℝ) : ownTime v T ^ 2 = T ^ 2 - ‖T • v‖ ^ 2 := by
  unfold ownTime
  rw [mul_pow, Real.sq_sqrt (by nlinarith [norm_nonneg v]), norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring

theorem own_pos {v : E3} (hv : ‖v‖ < 1) {T : ℝ} (hT : 0 < T) : 0 < ownTime v T :=
  mul_pos hT (Real.sqrt_pos.2 (by nlinarith [norm_nonneg v]))

/-- **One number for each pair.** -/
theorem family {u v : E3} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) {T T' : ℝ} (hT : 0 < T) (hT' : 0 < T') (h : Meets u v T T') :
    ownTime u T ≤ ownTime v T' ∧
      ownTime v T' ^ 2 + ownTime u T ^ 2 =
        2 * ((1 - inner ℝ u v) / (√(1 - ‖u‖ ^ 2) * √(1 - ‖v‖ ^ 2))) * (ownTime v T' * ownTime u T) := by
  have pu : 0 < √(1 - ‖u‖ ^ 2) := Real.sqrt_pos.2 (by nlinarith [norm_nonneg u])
  have pv : 0 < √(1 - ‖v‖ ^ 2) := Real.sqrt_pos.2 (by nlinarith [norm_nonneg v])
  have d : 0 ≤ T' - T := h ▸ norm_nonneg _
  constructor
  · refine le_of_sq_le_sq ?_ (own_pos hv hT').le
    rw [own_sq hu, own_sq hv]
    have tri : ‖T' • v‖ ≤ ‖T • u‖ + (T' - T) := by
      rw [← h]; simpa using norm_add_le (T • u) (T' • v - T • u)
    have s : ‖T • u‖ ≤ T := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hT]; nlinarith
    nlinarith [norm_nonneg (T' • v), norm_nonneg (T • u)]
  · have e := norm_sub_sq_real (T' • v) (T • u)
    rw [h, inner_smul_left, inner_smul_right, real_inner_comm] at e
    simp only [conj_trivial] at e
    rw [own_sq hu, own_sq hv]
    unfold ownTime
    field_simp
    linarith

/-- **The ratio does not change with time.** -/
theorem no_drift {u v : E3} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) {T T' S S' : ℝ} (hT : 0 < T) (hT' : 0 < T') (hS : 0 < S) (hS' : 0 < S')
    (h : Meets u v T T') (g : Meets u v S S') : ownTime v T' / ownTime u T = ownTime v S' / ownTime u S := by
  obtain ⟨a, b⟩ := family hu hv hT hT' h
  obtain ⟨c, d⟩ := family hu hv hS hS' g
  have p1 := own_pos hu hT
  have p2 := own_pos hu hS
  have q1 := own_pos hv hT'
  have q2 := own_pos hv hS'
  rw [div_eq_div_iff p1.ne' p2.ne']
  generalize (1 - inner ℝ u v) / (√(1 - ‖u‖ ^ 2) * √(1 - ‖v‖ ^ 2)) = c at b d
  have e : (ownTime v T' * ownTime u S - ownTime v S' * ownTime u T) * (ownTime v T' * ownTime v S' - ownTime u T * ownTime u S) = 0 := by
    linear_combination (ownTime v S' * ownTime u S) * b - (ownTime v T' * ownTime u T) * d
  rcases mul_eq_zero.1 e with e | e
  · linarith
  · have x : ownTime v T' = ownTime u T := by nlinarith
    have y : ownTime v S' = ownTime u S := by nlinarith
    rw [x, y]; ring

/-- So any two fronts arrive as far apart as they left, times the same number. -/
theorem intervals {u v : E3} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) {T T' S S' : ℝ} (hT : 0 < T) (hT' : 0 < T') (hS : 0 < S) (hS' : 0 < S')
    (h : Meets u v T T') (g : Meets u v S S') :
    ownTime v S' - ownTime v T' = ownTime v T' / ownTime u T * (ownTime u S - ownTime u T) := by
  have e := no_drift hu hv hT hT' hS hS' h g
  have p1 := own_pos hu hT
  have p2 := own_pos hu hS
  rw [mul_sub]
  nth_rewrite 1 [e]
  rw [div_mul_cancel₀ _ p2.ne', div_mul_cancel₀ _ p1.ne']

theorem meets_back {u v : E3} : (1 - inner ℝ u v) / (√(1 - ‖u‖ ^ 2) * √(1 - ‖v‖ ^ 2)) =
    (1 - inner ℝ v u) / (√(1 - ‖v‖ ^ 2) * √(1 - ‖u‖ ^ 2)) := by rw [real_inner_comm, mul_comm (√_)]

/-- **The law.** The receiver `v` sends at the tick `T₁`, the node `u` answers at `T`, the answer comes back at `T₂`. `K` is the ratio.
Half the time of the echo is `(1 − 1/K²)/2` of the receiver's time. -/
theorem echo_law {u v : E3} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) {T₁ T T₂ : ℝ} (h1 : 0 < T₁) (h : 0 < T) (h2 : 0 < T₂)
    (out : Meets v u T₁ T) (back : Meets u v T T₂) :
    let K := ownTime v T₂ / ownTime u T
    (ownTime v T₂ - ownTime v T₁) / 2 = ownTime v T₂ * (1 - 1 / K ^ 2) / 2 := by
  intro K
  obtain ⟨a, b⟩ := family hv hu h1 h out
  obtain ⟨c, d⟩ := family hu hv h h2 back
  rw [← meets_back] at b
  have p1 := own_pos hv h1
  have p := own_pos hu h
  have p2 := own_pos hv h2
  generalize (1 - inner ℝ u v) / (√(1 - ‖u‖ ^ 2) * √(1 - ‖v‖ ^ 2)) = c at b d
  have e : (ownTime v T₂ * ownTime v T₁ - ownTime u T ^ 2) * (ownTime v T₂ - ownTime v T₁) = 0 := by
    linear_combination ownTime v T₁ * d - ownTime v T₂ * b
  have k : ownTime v T₂ * ownTime v T₁ = ownTime u T ^ 2 := by
    rcases mul_eq_zero.1 e with e | e
    · linarith
    · nlinarith
  simp only [K]
  field_simp
  linear_combination -k

/-- **With tick counts as the clocks the law is another one.** The receiver rests. The ratio `K = 1 + ‖u‖` stays below `2`. -/
theorem tick_law {u : E3} (hu : ‖u‖ < 1) {T₁ T T₂ : ℝ} (h : 0 < T) (out : Meets 0 u T₁ T) (back : Meets u 0 T T₂) :
    T₂ / T = 1 + ‖u‖ ∧ T₂ / T < 2 ∧ (T₂ - T₁) / 2 = T₂ * (1 - 1 / (T₂ / T)) := by
  have a : T * ‖u‖ = T - T₁ := by simpa [Meets, norm_smul, abs_of_pos h] using out
  have b : T * ‖u‖ = T₂ - T := by simpa [Meets, norm_smul, abs_of_pos h] using back
  have e : T₂ / T = 1 + ‖u‖ := by rw [div_eq_iff h.ne']; linarith
  have h2 : T₂ ≠ 0 := by nlinarith [norm_nonneg u]
  refine ⟨e, by rw [e]; linarith, ?_⟩
  field_simp
  linarith

/-- **As a stretch.** The kept step label of `Waves` gives the same ratio if the factor is own time. -/
theorem as_stretch {k τ τ' : ℝ} (hk : 0 < k) (h : 0 < τ) (h' : 0 < τ') : Waves.rate 0 k τ / Waves.rate 0 k τ' = τ' / τ := by
  have e {a : ℝ} (ha : 0 < a) : Waves.rate 0 k a = k / a := by
    rw [Waves.rate, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (by positivity)]
  rw [e h, e h']; field_simp

end E8Transitions.Redshift
