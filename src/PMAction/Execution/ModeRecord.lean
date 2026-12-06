import PMAction.Execution.RestExecution
import PMAction.AlignedRestPhase
import PMAction.CommonResponse

/-!
# A record on an eigenmode: the admitted execution on its substrate state

One shape for every record that occupies an eigenmode `v` (energy `E`) of a Hamiltonian `H`.
The state is the clock and the occupied amplitude `(n, psi)`, starting at `(0, v)`. One tick
advances the clock and applies the full update `modeUpdate H tau = exp(-i tau H)`; on the mode it is
the phase `exp(-i E tau)` (`modeUpdate_mode`, from `AlignedRestPhase.exponential_eigenvector`), so
the eigenphase per tick is `theta = E tau`. The reading takes the reserve from the clock and the
feedback from the amplitude norm relative to the start (`CommonResponse.nsq`); the norm is
conserved (`nsq_phase`), so the feedback reads `1` at every tick and Governor is read from the
amplitude itself.

`modeRecord` is the execution, read into `RestExecution.model` with a supplied `UnitaryProtocol`;
`modeRecord_six_pillars`: with a coherent Protocol and `E tau <= pi`, all six pillars.
`recordBooking_eq`: the capacity the record books over `T` ticks (`CommonResponse.bookedCapacity`,
one visit per tick, the flag of the one-tick update). Instances: `RestProtocol.restRecord` (the gapped rest branch), `MovingRecord.lightRecord` (the light
block in motion). The position is read in the record's own cell (`0`).
-/

noncomputable section
namespace PMAction.Execution.ModeRecord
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

end PMAction.Execution.ModeRecord
