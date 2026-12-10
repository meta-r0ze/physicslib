import PMAction.Execution.RestExecution
import PMAction.AlignedRestPhase
import PMAction.CommonResponse
import PMSubstrate.ClockScale
import PMAction.TollAmplitude
import PersistenceMechanics.TickRegistration

/-!
# A record on an eigenmode: the admitted execution on its substrate state

One shape for every record that occupies an eigenmode `v` (energy `E`) of a Hamiltonian `H`.
The state is the clock and the occupied amplitude `(n, psi)`, starting at `(0, v)`. One tick
advances the clock and applies the full update `modeUpdate H tau = exp(-i tau H)`; on the mode it is
the phase `exp(-i E tau)` (`modeUpdate_mode`, from `AlignedRestPhase.exponential_eigenvector`), so
the eigenphase per tick is `theta = E tau`. The tick is forced: the canonical conversion
`OccupancyCost.massEvents` reads `theta` as the record's mass `E` exactly at
`tau = 1/Delta` electron time units (`tick_forced`, `PMSubstrate.ClockScale.recordTick`), so a
single mode record carries at most `pi Delta` electron masses (`single_line_iff`). The reading takes the reserve from the clock and the
feedback from the amplitude norm relative to the start (`CommonResponse.nsq`); the norm is
conserved (`nsq_phase`), so the feedback reads `1` at every tick and Governor is read from the
amplitude itself.

`modeRecord` is the execution, read into `RestExecution.model` with a supplied `UnitaryProtocol`;
`modeRecord_six_pillars`: with a coherent Protocol and `E tau <= pi`, all six pillars.
`recordBooking_eq`: the capacity the record books over `T` ticks (`CommonResponse.bookedCapacity`,
one visit per tick, the flag of the one-tick update); `recordBooking_toll`: one registration per
visit, so the booking is the record's Toll in `TollAmplitude`'s unit. Instances: `RestProtocol.restRecord` (the gapped rest branch), `MovingRecord.lightRecord` (the light
block in motion). The position is read in the record's own cell (`0`).
-/

noncomputable section
namespace PMAction.Execution.ModeRecord
open PersistenceMechanics.Execution
open Matrix PersistenceMechanics PersistenceMechanics.PillarNecessity PersistenceMechanics.UnitaryPillars
open PMAction.CommonResponse (nsq)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem phase_unit (x : ℝ) :
    star (Complex.exp ((x : ℂ) * Complex.I)) * Complex.exp ((x : ℂ) * Complex.I) = 1 := by
  rw [Complex.star_def, Complex.conj_mul', Complex.norm_exp_ofReal_mul_I]
  norm_num

omit [DecidableEq ι] in
/-- **A phase keeps the norm.** -/
theorem nsq_phase (x : ℝ) (v : ι → ℂ) :
    nsq (Complex.exp ((x : ℂ) * Complex.I) • v) = nsq v := by
  unfold CommonResponse.nsq
  rw [star_smul, smul_dotProduct, dotProduct_smul, smul_smul, phase_unit, one_smul]

omit [DecidableEq ι] in
theorem nsq_eq (v : ι → ℂ) : nsq v = ∑ i, Complex.normSq (v i) := by
  unfold CommonResponse.nsq
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Complex.normSq_apply, Complex.mul_re]

omit [DecidableEq ι] in
/-- A vector with a unit component has positive norm. -/
theorem nsq_pos_of_unit (v : ι → ℂ) (i : ι) (h : v i = 1) : 0 < nsq v := by
  rw [nsq_eq]
  have hs := Finset.single_le_sum (f := fun j => Complex.normSq (v j))
    (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
  simp only [h, Complex.normSq_one] at hs
  linarith

/-- The full one-tick update of duration `tau`. -/
def modeUpdate (H : Matrix ι ι ℂ) (τ : ℝ) : Matrix ι ι ℂ :=
  NormedSpace.exp ((-Complex.I * (τ : ℂ)) • H)

/-- **On the occupied mode the full update is its phase** `exp(-i E tau)`. -/
theorem modeUpdate_mode (H : Matrix ι ι ℂ) (v : ι → ℂ) (E τ : ℝ) (hv : H *ᵥ v = (E : ℂ) • v) :
    modeUpdate H τ *ᵥ v = Complex.exp (((-(E * τ) : ℝ) : ℂ) * Complex.I) • v := by
  rw [modeUpdate, AlignedRestPhase.exponential_eigenvector _ _ _ _ hv]
  congr 2
  push_cast
  ring

/-- **The mode lands on its own ray each tick**: the update is a phase on it. -/
theorem mode_lands_on_its_ray (H : Matrix ι ι ℂ) (v : ι → ℂ) (E τ : ℝ)
    (hv : H *ᵥ v = (E : ℂ) • v) :
    Submodule.span ℂ {modeUpdate H τ *ᵥ v} = Submodule.span ℂ {v} := by
  rw [modeUpdate_mode H v E τ hv]
  exact Submodule.span_singleton_smul_eq (Complex.exp_ne_zero _).isUnit v

open Classical in
/-- **A coherent mode registers nothing beyond its refresh** (`TickRegistration.return_free`): its
step lands on its own ray, the refresh state. This is the Protocol instrument's reading of a locked
exchange: coherent exchange is not a counted transition; only a landing on another state is. -/
theorem mode_tick_registers_nothing {τ' : Type*} (t : τ') (H : Matrix ι ι ℂ) (v : ι → ℂ) (E τ : ℝ)
    (hv : H *ᵥ v = (E : ℂ) • v) :
    TickRegistration.registered (Submodule.span ℂ {v})
      [(t, Submodule.span ℂ {modeUpdate H τ *ᵥ v})] = ∅ :=
  TickRegistration.return_free _ _ (by simp [mode_lands_on_its_ray H v E τ hv])

/-- **The tick of a record.** The update advances the mode by `E τ` per tick, and the canonical
conversion reads that phase as the mass `E` exactly at the physical tick `ClockScale.recordTick`
(`1/Delta` electron time units). -/
theorem tick_forced (H : Matrix ι ι ℂ) (v : ι → ℂ) {E τ : ℝ} (hv : H *ᵥ v = (E : ℂ) • v)
    (hE : E ≠ 0) :
    modeUpdate H τ *ᵥ v = Complex.exp (((-(E * τ) : ℝ) : ℂ) * Complex.I) • v ∧
      (PMSubstrate.OccupancyCost.massEvents (E * τ) = E ↔
        τ = PMSubstrate.ClockScale.recordTick.electronUnits) :=
  ⟨modeUpdate_mode H v E τ hv, PMSubstrate.ClockScale.mass_reading_iff hE⟩

/-- **One line holds at most `pi Delta` electron masses.** At the physical tick a mode's per-tick
phase `E/Delta` is inside the principal branch (`principal_range`) exactly when `E ≤ pi Delta`
(`PMSubstrate.capacityTerm`, about `135` electron masses). A heavier object is not one mode record:
it spans at least `ceil(m/(pi Delta))` lines (KA `LineCount.electron_unit_line_count`). -/
theorem single_line_iff {E : ℝ} :
    E * PMSubstrate.ClockScale.recordTick.electronUnits ≤ Real.pi ↔
      E ≤ Real.pi * (PMSubstrate.E8Values.Delta : ℝ) := by
  have hD : (0 : ℝ) < (PMSubstrate.E8Values.Delta : ℝ) := by
    rw [PMSubstrate.E8Values.Delta_eq]; norm_num
  show E * (1 / (PMSubstrate.E8Values.Delta : ℝ)) ≤ Real.pi ↔ _
  rw [mul_one_div, div_le_iff₀ hD]

/-- The occupied amplitude after `t` ticks. -/
def amplitude (v : ι → ℂ) (E τ : ℝ) (t : ℕ) : ι → ℂ :=
  Complex.exp (((-(E * τ * t)) : ℝ) * Complex.I) • v

/-- One tick: the clock advances and the full update acts on the amplitude. -/
def modeTick (H : Matrix ι ι ℂ) (τ : ℝ) (s : ℕ × (ι → ℂ)) : ℕ × (ι → ℂ) :=
  (s.1 + 1, modeUpdate H τ *ᵥ s.2)

theorem modeTick_iterate (H : Matrix ι ι ℂ) (v : ι → ℂ) (E τ : ℝ) (hv : H *ᵥ v = (E : ℂ) • v)
    (t : ℕ) : (modeTick H τ)^[t] (0, v) = (t, amplitude v E τ t) := by
  induction t with
  | zero => simp [amplitude]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [modeTick, amplitude, Matrix.mulVec_smul, modeUpdate_mode H v E τ hv, smul_smul,
      ← Complex.exp_add, Nat.cast_succ]
    congr 3
    push_cast
    ring

/-- The reading: reserve from the clock, feedback the norm relative to the start. -/
def modeRead (v : ι → ℂ) (θ : ℝ) (s : ℕ × (ι → ℂ)) : State ℝ :=
  ⟨(s.1 : ℝ) * (Real.pi - θ), 0, θ, nsq s.2 / nsq v⟩

/-- **A record on the eigenmode `v` of `H`**, with Protocol reading `p` and tick duration `tau`. -/
def modeRecord (H : Matrix ι ι ℂ) (v : ι → ℂ) (E : ℝ) (hv : H *ᵥ v = (E : ℂ) • v)
    (hn : 0 < nsq v) (p : UnitaryProtocol) (τ : ℝ) (hθ : 0 < E * τ) :
    AdmittedExecution ℝ UnitaryProtocol where
  Sub := ℕ × (ι → ℂ)
  tick := modeTick H τ
  start := (0, v)
  read := modeRead v (E * τ)
  model := RestExecution.model p (E * τ) hθ
  reads_trace := by
    intro t
    rw [modeTick_iterate H v E τ hv]
    simp only [modeRead, amplitude, nsq_phase, div_self hn.ne']
    rfl

/-- **A record on an eigenmode has all six pillars** when its Protocol is coherent and its
eigenphase per tick is at most `pi`. -/
theorem modeRecord_six_pillars (H : Matrix ι ι ℂ) (v : ι → ℂ) (E : ℝ) (hv : H *ᵥ v = (E : ℂ) • v)
    (hn : 0 < nsq v) (p : UnitaryProtocol) (hc : p.Coherent) (τ : ℝ) (hθ : 0 < E * τ)
    (hπ : E * τ ≤ Real.pi) :
    let m := (modeRecord H v E hv hn p τ hθ).model
    Capacity m ∧ Margin m ∧ Map m ∧ Protocol m ∧ Toll m ∧ Governor m :=
  (modeRecord H v E hv hn p τ hθ).six_pillars
    (RestExecution.restExecution_persists p hc (E * τ) hθ hπ)

/-! ## Booked capacity of the record

`CommonResponse.bookedCapacity` sums a resource times a flag over visits. For a record the visits
are its ticks and the flag of each visit is the state flag of the one-tick update on the occupied
amplitude. That flag is the same at every tick (`mode_flag_const`) and equals
`|1 - exp(-i E tau)|^2 nsq v / 4` (`mode_flag_value`, `= sin^2(E tau / 2) nsq v`). So `T` ticks book
`toll * T` times that flag (`recordBooking_eq`). The toll per visit is the one remaining input. -/

omit [DecidableEq ι] in
theorem nsq_smul (c : ℂ) (v : ι → ℂ) : nsq (c • v) = Complex.normSq c * nsq v := by
  unfold CommonResponse.nsq
  rw [star_smul, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul, Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self, Complex.re_ofReal_mul]

/-- **The record's flag is the same at every tick.** -/
theorem mode_flag_const (H : Matrix ι ι ℂ) (v : ι → ℂ) (E τ : ℝ) (t : ℕ) :
    CommonResponse.stateFlag (modeUpdate H τ) (amplitude v E τ t) =
      CommonResponse.stateFlag (modeUpdate H τ) v := by
  unfold CommonResponse.stateFlag amplitude
  rw [Matrix.mulVec_smul, ← smul_sub, nsq_phase]

/-- The flag's value: `|1 - exp(-i E tau)|^2 nsq v / 4`. -/
theorem mode_flag_value (H : Matrix ι ι ℂ) (v : ι → ℂ) (E τ : ℝ) (hv : H *ᵥ v = (E : ℂ) • v) :
    CommonResponse.stateFlag (modeUpdate H τ) v =
      Complex.normSq (1 - Complex.exp (((-(E * τ) : ℝ) : ℂ) * Complex.I)) * nsq v / 4 := by
  unfold CommonResponse.stateFlag
  rw [modeUpdate_mode H v E τ hv, ← nsq_smul, sub_smul, one_smul]

/-- The capacity booked by the record over `T` ticks at `toll` per visit. -/
def recordBooking (H : Matrix ι ι ℂ) (v : ι → ℂ) (E τ : ℝ) (T : ℕ) (toll : ℝ) : ℝ :=
  CommonResponse.bookedCapacity (Finset.range T) (fun _ => toll)
    (fun t => CommonResponse.stateFlag (modeUpdate H τ) (amplitude v E τ t))

/-- **The record books `toll * T * flag`.** -/
theorem recordBooking_eq (H : Matrix ι ι ℂ) (v : ι → ℂ) (E τ : ℝ) (T : ℕ) (toll : ℝ) :
    recordBooking H v E τ T toll = toll * T * CommonResponse.stateFlag (modeUpdate H τ) v := by
  unfold recordBooking
  rw [CommonResponse.booked_capacity_const]
  simp only [mode_flag_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-! ## The principal branch: where the flag readout tells phases apart

The record reads its phase per tick through the flag of the one-tick update,
`|1 - exp(-i x)|^2 / 4 = sin^2(x/2)` (`flag_eq_sin_sq`, with `mode_flag_value`). That readout tells
phases apart exactly on `[0, pi]`: `principal_range` (`[0, b]` is read injectively iff `b <= pi`;
past `pi`, `x` and `2 pi - x` give the same flag). So the tolerance of a phase record and the
phase budget of a line are both `pi`: the range the native readout can distinguish. -/

/-- **The resource per visit is one registration.** The record is visited once per tick by its own
one-tick update; the visit registers with probability its state flag, and a registration counts
once at the unit scale (`TollAmplitude.unflagged_scale`: `k = 1`, the Toll is counted in expected
registrations). So the booking at toll `1` is the record's scheduled Toll over `T` ticks: no floor,
unit weights (`TollAmplitude.weightedFlagCost`), and its wire amplitude is
`attenuationWeight 1` of it (`TollAmplitude.schedule_factorizes`). -/
theorem recordBooking_toll (H : Matrix ι ι ℂ) (v : ι → ℂ) (E τ : ℝ) (T : ℕ) :
    recordBooking H v E τ T 1 =
      TollAmplitude.weightedFlagCost 0 (fun _ : Fin T => (1 : ℝ))
        (fun _ => CommonResponse.stateFlag (modeUpdate H τ) v) := by
  rw [recordBooking_eq]
  unfold TollAmplitude.weightedFlagCost
  simp

/-- The flag of a phase `x`: `|1 - exp(-i x)|^2 = 4 sin^2(x/2)`. -/
theorem flag_eq_sin_sq (x : ℝ) :
    Complex.normSq (1 - Complex.exp (((-x : ℝ) : ℂ) * Complex.I)) = 4 * Real.sin (x / 2) ^ 2 := by
  rw [Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
  have h := Real.sin_sq_eq_half_sub (x / 2)
  rw [show 2 * (x / 2) = x by ring] at h
  linear_combination Real.sin_sq_add_cos_sq x - 4 * h

/-- **The flag readout tells phases apart exactly on `[0, pi]`.** -/
theorem principal_range (b : ℝ) (hb : 0 ≤ b) :
    Set.InjOn (fun x : ℝ => Real.sin (x / 2) ^ 2) (Set.Icc 0 b) ↔ b ≤ Real.pi := by
  constructor
  · intro hinj
    by_contra hgt
    push Not at hgt
    by_cases h2 : b ≤ 2 * Real.pi
    · have hmem1 : b ∈ Set.Icc 0 b := ⟨hb, le_rfl⟩
      have hmem2 : 2 * Real.pi - b ∈ Set.Icc 0 b := ⟨by linarith, by linarith⟩
      have heq : Real.sin (b / 2) ^ 2 = Real.sin ((2 * Real.pi - b) / 2) ^ 2 := by
        rw [show (2 * Real.pi - b) / 2 = Real.pi - b / 2 by ring, Real.sin_pi_sub]
      have := hinj hmem1 hmem2 heq
      linarith
    · push Not at h2
      have hmem1 : (0 : ℝ) ∈ Set.Icc 0 b := ⟨le_rfl, hb⟩
      have hmem2 : 2 * Real.pi ∈ Set.Icc 0 b := ⟨by positivity, h2.le⟩
      have heq : Real.sin (0 / 2) ^ 2 = Real.sin (2 * Real.pi / 2) ^ 2 := by
        rw [show 2 * Real.pi / 2 = Real.pi by ring, Real.sin_pi]; simp
      have := hinj hmem1 hmem2 heq
      linarith [Real.pi_pos]
  · intro hπ x hx y hy hxy
    have hx2 : x / 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2]⟩
    have hy2 : y / 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [hy.1, Real.pi_pos], by linarith [hy.2]⟩
    have hsx : 0 ≤ Real.sin (x / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1]) (by linarith [hx.2])
    have hsy : 0 ≤ Real.sin (y / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hy.1]) (by linarith [hy.2])
    have hs : Real.sin (x / 2) = Real.sin (y / 2) :=
      (pow_left_inj₀ hsx hsy two_ne_zero).mp hxy
    have := Real.strictMonoOn_sin.injOn hx2 hy2 hs
    linarith

/-! ## A stationary record does not drift

A zero mode (`H v = 0`, the reference background) is fixed by the full update
(`stationary_fixed`): its eigenphase per tick is `0`. The six-pillar model class has positive drift
(`PillarNecessity.Model.drift_pos`), so a stationary record lies outside it: Map and Protocol are
not forced on it; its budget (Capacity) and the tick floor (Toll) remain. This is the vacuum cell's
record. -/

/-- **A zero mode is fixed by the full update.** -/
theorem stationary_fixed (H : Matrix ι ι ℂ) (v : ι → ℂ) (hv : H *ᵥ v = 0) (τ : ℝ) :
    modeUpdate H τ *ᵥ v = v := by
  have h : H *ᵥ v = ((0 : ℝ) : ℂ) • v := by rw [hv]; simp
  rw [modeUpdate_mode H v 0 τ h]
  simp

/-- **The flag does not see the branch sign.** A phase `x` and its opposite give the same flag,
so the record's booking (`recordBooking_eq`) is the same on the `E` and `-E` branches. -/
theorem flag_branch_symm (x : ℝ) :
    Complex.normSq (1 - Complex.exp (((-x : ℝ) : ℂ) * Complex.I)) =
      Complex.normSq (1 - Complex.exp (((-(-x) : ℝ) : ℂ) * Complex.I)) := by
  rw [flag_eq_sin_sq, flag_eq_sin_sq, neg_div, Real.sin_neg, neg_sq]

/-- **A composite's booking**: its lines' record bookings plus its interface overhead over `T`
ticks. Costs add as expected counts (`PersistenceMechanics.EventCount.expected_count_linear`). -/
def compositeBooking {n : ℕ} (H : Fin n → Matrix ι ι ℂ) (v : Fin n → ι → ℂ) (E : Fin n → ℝ)
    (τ : ℝ) (T : ℕ) (toll overhead : ℝ) : ℝ :=
  ∑ i, recordBooking (H i) (v i) (E i) τ T toll + T * overhead

/-- The composite books `toll · T` times its lines' flags, plus `T` times its overhead. -/
theorem compositeBooking_eq {n : ℕ} (H : Fin n → Matrix ι ι ℂ) (v : Fin n → ι → ℂ)
    (E : Fin n → ℝ) (τ : ℝ) (T : ℕ) (toll overhead : ℝ) :
    compositeBooking H v E τ T toll overhead =
      toll * T * ∑ i, CommonResponse.stateFlag (modeUpdate (H i) τ) (v i) + T * overhead := by
  unfold compositeBooking
  simp only [recordBooking_eq, Finset.mul_sum]

end PMAction.Execution.ModeRecord
