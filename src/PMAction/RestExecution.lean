import PMAction.AdmittedExecution
import PMSubstrate.E8Values

/-!
# The record at rest as an admitted execution

The first instance of `AdmittedExecution` (PMAction TODO, Admission): a record that sits on its
site (a pure time step, no spatial motion), read pillar by pillar.

| Pillar | Reading | Here |
| --- | --- | --- |
| Toll | one tick: the update is discrete | `tollFloor = 1` |
| Governor | the amplitude norm; the update's factors are unitary (`Admission.direction_admitted`, `coin_admitted`), so the gain is 1 (`UnitaryPillars.feedback_governor`) | `gain = 1`, norm 1 |
| Map | the held reference phase; drift one radian per refresh, `1/Delta` per tick (the `OccupancyCost` unit); restored every tick (TierPersistence) | `mapGain = 1`, `drift = 1/Delta` |
| Margin | displacement from the site in link units; a displacement under half a link returns to the same site (`nearest_site`) | `viable = (-1/2, 1/2)`, radius `1/2` |
| Protocol | the two walls: exchange and per-tick drives | `WallInputs` (open: PMAction TODO, wall and wire inputs) |
| Capacity | intake per tick from the refresh, equal to the demand | `CapacityInputs` (open: the refresh intake) |

The two walls start at their stationary difference `(driveA - driveB) / (2 exchange)` and keep it;
their sum advances by `driveA + driveB` per tick. The substrate state here is the tick count; the
packet and the wall amplitudes enter through the readings. With the two open inputs supplied, the
record persists (`restExecution_persists`), so it has all six pillars
(`AdmittedExecution.six_pillars`).
-/

noncomputable section
namespace PMAction.RestExecution
open PersistenceMechanics PersistenceMechanics.PillarNecessity PMSubstrate.E8Values

/-- What the walls supply (Protocol). Open: PMAction TODO, wall and wire inputs. -/
structure WallInputs where
  exchange : ℝ
  exchange_pos : 0 < exchange
  exchange_le_half : exchange ≤ 1 / 2
  driveA : ℝ
  driveB : ℝ
  different : driveB < driveA

/-- What the refresh supplies per tick (Capacity), equal to the demand. Open: the refresh intake. -/
structure CapacityInputs where
  rate : ℝ
  rate_nonneg : 0 ≤ rate

/-- **Nearest site.** A displacement under half a link rounds to the same site. -/
theorem nearest_site {δ : ℝ} (h : |δ| < 1 / 2) : round δ = 0 := by
  obtain ⟨h1, h2⟩ := abs_lt.mp h
  rw [round_eq, Int.floor_eq_zero_iff, Set.mem_Ico]
  constructor <;> linarith

/-- The walls' stationary difference. -/
def gap (w : WallInputs) : ℝ := (w.driveA - w.driveB) / (2 * w.exchange)

theorem gap_pos (w : WallInputs) : 0 < gap w := by
  unfold gap
  have := w.exchange_pos
  have := w.different
  apply div_pos <;> linarith

/-- The drift per tick: one radian per refresh. -/
def drift : ℝ := 1 / (Delta : ℝ)

theorem drift_pos : 0 < drift := by unfold drift; rw [Delta_eq]; norm_num

/-- The reading at tick `t`. -/
def trace (w : WallInputs) (c : CapacityInputs) (t : ℕ) : State ℝ :=
  ⟨c.rate, 0, drift, ((t : ℝ) * (w.driveA + w.driveB) + gap w) / 2,
    ((t : ℝ) * (w.driveA + w.driveB) - gap w) / 2, 1⟩

/-- The read model of the record at rest. -/
def model (w : WallInputs) (c : CapacityInputs) : Model ℝ where
  trace := trace w c
  intake := c.rate
  demand := c.rate
  intake_nonneg := c.rate_nonneg
  demand_nonneg := c.rate_nonneg
  reserve_step := by intro t; simp [trace]
  viable := Set.Ioo (-1 / 2) (1 / 2)
  nonviable := ⟨1, by norm_num [Set.mem_compl_iff, Set.mem_Ioo]⟩
  radius := 1 / 2
  radius_pos := by norm_num
  reference := 0
  recordBound := drift
  mapGain := 1
  mapGain_nonneg := by norm_num
  mapGain_le_one := le_rfl
  drift := drift
  drift_pos := drift_pos
  record_step := by intro t; simp [trace]
  exchange := w.exchange
  coherenceBound := gap w
  exchange_nonneg := w.exchange_pos.le
  exchange_le_half := w.exchange_le_half
  driveA := w.driveA
  driveB := w.driveB
  different_drives := w.different
  first_step := by
    intro t
    have he : w.exchange ≠ 0 := w.exchange_pos.ne'
    simp only [trace, gap]
    push_cast
    field_simp
    ring
  second_step := by
    intro t
    have he : w.exchange ≠ 0 := w.exchange_pos.ne'
    simp only [trace, gap]
    push_cast
    field_simp
    ring
  tollFloor := 1
  toll_nonneg := by norm_num
  gain := 1
  feedbackBound := 1
  capped := false
  feedback_initial := by simp [trace]
  feedback_step := by intro t; simp [trace]

/-- **The record at rest persists**, given the walls and the refresh intake. -/
theorem restExecution_persists (w : WallInputs) (c : CapacityInputs) : Persists (model w c) := by
  constructor
  · intro t delta hd
    have hb : |delta| < 1 / 2 := by simpa [model, Real.norm_eq_abs] using hd
    obtain ⟨hl, hu⟩ := abs_lt.mp hb
    have hg := gap_pos w
    have hdr := drift_pos
    dsimp only [Viable, perturb, model, trace]
    refine ⟨c.rate_nonneg, ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
      abs_le.mpr ⟨by linarith, by linarith⟩, le_rfl⟩
  · intro dt hd T
    obtain ⟨N, hN⟩ := Pillars.toll_excludes_zeno (c := 1) (by norm_num) (fun k => (hd k).2) T
    exact ⟨N, hN N le_rfl⟩

/-- The tick count after `t` ticks. -/
theorem ticks (t : ℕ) : (fun n : ℕ => n + 1)^[t] 0 = t := by
  induction t with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]

/-- **The record at rest as an admitted execution.** -/
def restExecution (w : WallInputs) (c : CapacityInputs) : AdmittedExecution ℝ where
  Sub := ℕ
  tick := fun n => n + 1
  start := 0
  read := trace w c
  model := model w c
  reads_trace := by intro t; rw [ticks]; rfl

theorem restExecution_six_pillars (w : WallInputs) (c : CapacityInputs) :
    Capacity (model w c) ∧ Margin (model w c) ∧ Map (model w c) ∧ Protocol (model w c) ∧
      Toll (model w c) ∧ Governor (model w c) :=
  (restExecution w c).six_pillars (restExecution_persists w c)

end PMAction.RestExecution
