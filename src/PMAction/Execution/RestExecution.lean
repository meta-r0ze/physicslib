import PMAction.Execution.AdmittedExecution
import PersistenceMechanics.UnitaryPillars
import PMSubstrate.OccupancyCost

/-!
# The record at rest as an admitted execution

The first instance of `AdmittedExecution` (PMAction OVERVIEW, "Execution"): a record that sits on its
site (a pure time step, no spatial motion), read pillar by pillar.

| Pillar | Reading | Here |
| --- | --- | --- |
| Toll | one tick: the update is discrete | `tollFloor = 1` |
| Governor | the amplitude norm; the update's factors are unitary (`Admission.direction_admitted`, `coin_admitted`), so the gain is 1 (`UnitaryPillars.feedback_governor`) | `gain = 1`, norm 1 |
| Map | the held reference phase; drift the mode's eigenphase `theta` per tick (from the update); tolerance `pi`, the principal phase branch (the range the flag readout tells apart, `ModeRecord.principal_range`); the gain must cover the drift, `theta <= mapGain * pi` (`map_gain_covers`, `PillarNecessity.drift_le_gain_bound`) | `mapGain = 1`, `drift = theta`, `recordBound = pi` |
| Margin | displacement from the site in link units; the viable cell is the interior of the positions read as the record's own site (`viable_is_site_cell`, `nearest_site`) | `viable = (-1/2, 1/2)`, radius `1/2` |
| Protocol | the two walls as a `UnitaryPillars.UnitaryProtocol`: unequal drives, coupling, locked ratio | an input `p` with `p.Coherent`; at rest `RestProtocol.actualRestProtocol` (the pair first-wall `beta = +1` / reference site 0 of `ReferenceDetuning.Hw d 0`, coupled by the hop; `rest_record_persists`); in motion `MovingRecord.movingProtocol` (coherent iff the light mass `m != 0`) |
| Capacity | intake: the line's principal-phase budget, `pi` per tick (`AlignedRestPhase.line_phase_bound`; `pi * Delta` per refresh, KA `SectorPillarsCPG.lineIntake`); demand: the mode's eigenphase `theta` per tick, which the update advances (`ModeRecord.modeUpdate_mode`) | `intake = pi`, `demand = theta <= pi`; the reserve grows by `pi - theta` per tick |

The substrate state here is the tick count; `RestProtocol.restRecord` is the same execution on the
clock and the occupied amplitude, with feedback read from the amplitude norm. Given a coherent unitary wall Protocol, the record persists (`restExecution_persists`), so
it has all six pillars (`AdmittedExecution.six_pillars`); Protocol there is the coupling `J != 0`.
-/

noncomputable section
namespace PMAction.Execution.RestExecution
open Matrix PersistenceMechanics PersistenceMechanics.PillarNecessity PMSubstrate.E8Values
open PersistenceMechanics.UnitaryPillars (UnitaryProtocol)

/-- The electron's eigenphase: one event, `1/Delta` per tick (`OccupancyCost.cost_oneEvent`). -/
theorem electron_phase : PMSubstrate.OccupancyCost.massEvents (1 / (Delta : ℝ)) = 1 := by
  rw [PMSubstrate.OccupancyCost.massEvents_eq, Delta_eq]; norm_num

/-- **Nearest site.** A displacement under half a link rounds to the same site. -/
theorem nearest_site {δ : ℝ} (h : |δ| < 1 / 2) : round δ = 0 := by
  obtain ⟨h1, h2⟩ := abs_lt.mp h
  rw [round_eq, Int.floor_eq_zero_iff, Set.mem_Ico]
  constructor <;> linarith

/-- The reading at tick `t`. -/
def trace (θ : ℝ) (t : ℕ) : State ℝ :=
  ⟨(t : ℝ) * (Real.pi - θ), 0, θ, 1⟩

/-- The read model of the record at rest. -/
def model (p : UnitaryProtocol) (θ : ℝ) (hθ : 0 < θ) : Model ℝ UnitaryProtocol where
  trace := trace θ
  intake := Real.pi
  demand := θ
  intake_nonneg := Real.pi_pos.le
  demand_nonneg := hθ.le
  reserve_step := by intro t; simp only [trace]; push_cast; ring
  viable := Set.Ioo (-1 / 2) (1 / 2)
  nonviable := ⟨1, by norm_num [Set.mem_compl_iff, Set.mem_Ioo]⟩
  radius := 1 / 2
  radius_pos := by norm_num
  reference := 0
  recordBound := Real.pi
  mapGain := 1
  mapGain_nonneg := by norm_num
  mapGain_le_one := le_rfl
  drift := θ
  drift_pos := hθ
  record_step := by intro t; simp [trace]
  protocol := p
  tollFloor := 1
  toll_nonneg := by norm_num
  gain := 1
  feedbackBound := 1
  capped := false
  feedback_initial := by simp [trace]
  feedback_step := by intro t; simp [trace]

/-- **The record at rest persists**, given the walls and the refresh intake. -/
theorem restExecution_persists (p : UnitaryProtocol) (hc : p.Coherent) (θ : ℝ) (hθ : 0 < θ)
    (hπ : θ ≤ Real.pi) : Persists (model p θ hθ) := by
  refine ⟨?_, ?_, hc⟩
  · intro t delta hd
    have hb : |delta| < 1 / 2 := by simpa [model, Real.norm_eq_abs] using hd
    obtain ⟨hl, hu⟩ := abs_lt.mp hb
    dsimp only [Viable, perturb, model, trace]
    have hpi := Real.pi_pos
    refine ⟨mul_nonneg (Nat.cast_nonneg t) (by linarith), ⟨by linarith, by linarith⟩,
      abs_le.mpr ⟨by linarith, by linarith⟩, le_rfl⟩
  · intro dt hd T
    obtain ⟨N, hN⟩ := Pillars.toll_excludes_zeno (c := 1) (by norm_num) (fun k => (hd k).2) T
    exact ⟨N, hN N le_rfl⟩


/-- **Margin: the viable cell is the set of positions read as the record's own site**, without its
boundary. A displacement is read as the nearest site (`round`); the positions read as site `0` are
`[-1/2, 1/2)`, and its interior is the viable set. -/
theorem viable_is_site_cell :
    Set.Ioo (-1 / 2 : ℝ) (1 / 2) = interior {δ : ℝ | round δ = 0} := by
  have h : {δ : ℝ | round δ = 0} = Set.Ico (-1 / 2) (1 / 2) := by
    ext δ
    simp only [Set.mem_ofPred_eq, Set.mem_Ico, round_eq, Int.floor_eq_zero_iff]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [h, interior_Ico]

/-- **Map: the gain must cover the drift.** The record drifts by its eigenphase `theta` per tick and
its readout tolerates `pi`: the flag readout tells phases apart exactly on `[0, pi]`
(`ModeRecord.principal_range`; past `pi` a phase aliases). A persisting record needs `theta <= mapGain * pi`. -/
theorem map_gain_covers (p : UnitaryProtocol) (θ : ℝ) (hθ : 0 < θ)
    (hp : Persists (model p θ hθ)) : θ ≤ (model p θ hθ).mapGain * Real.pi :=
  drift_le_gain_bound _ hp

/-- The tick count after `t` ticks. -/
theorem ticks (t : ℕ) : (fun n : ℕ => n + 1)^[t] 0 = t := by
  induction t with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]

/-- **The record at rest as an admitted execution.** -/
def restExecution (p : UnitaryProtocol) (θ : ℝ) (hθ : 0 < θ) : AdmittedExecution ℝ UnitaryProtocol where
  Sub := ℕ
  tick := fun n => n + 1
  start := 0
  read := trace θ
  model := model p θ hθ
  reads_trace := by intro t; rw [ticks]; rfl

theorem restExecution_six_pillars (p : UnitaryProtocol) (hc : p.Coherent) (θ : ℝ) (hθ : 0 < θ)
    (hπ : θ ≤ Real.pi) :
    Capacity (model p θ hθ) ∧ Margin (model p θ hθ) ∧ Map (model p θ hθ) ∧ Protocol (model p θ hθ) ∧
      Toll (model p θ hθ) ∧ Governor (model p θ hθ) :=
  (restExecution p θ hθ).six_pillars (restExecution_persists p hc θ hθ hπ)

end PMAction.Execution.RestExecution
