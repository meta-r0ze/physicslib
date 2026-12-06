import PMAction.AdmittedExecution
import PMSubstrate.OccupancyCost

/-!
# The record at rest as an admitted execution

The first instance of `AdmittedExecution` (PMAction TODO, Admission): a record that sits on its
site (a pure time step, no spatial motion), read pillar by pillar.

| Pillar | Reading | Here |
| --- | --- | --- |
| Toll | one tick: the update is discrete | `tollFloor = 1` |
| Governor | the amplitude norm; the update's factors are unitary (`Admission.direction_admitted`, `coin_admitted`), so the gain is 1 (`UnitaryPillars.feedback_governor`) | `gain = 1`, norm 1 |
| Map | the held reference phase; drift the mode's eigenphase `theta` per tick; restored every tick (TierPersistence) | `mapGain = 1`, `drift = theta` |
| Margin | displacement from the site in link units; a displacement under half a link returns to the same site (`nearest_site`) | `viable = (-1/2, 1/2)`, radius `1/2` |
| Protocol | the two walls: exchange and per-tick drives | `WallInputs`; on the actual rest Hamiltonian (reference detuning: drives `d` and `0`, exchange the inter-wall hop) KA `SectorPillarsCPG.nonzero_energy_both_walls`, `nonzero_mode_locked`, `remove_hop_breaks_relative` |
| Capacity | intake: the line's principal-phase budget, `pi` per tick (`AlignedRestPhase.line_phase_bound`; `pi * Delta` per refresh, KA `SectorPillarsCPG.lineIntake`); demand: the mode's eigenphase `theta` per tick, which the update advances (`mode_phase_advance`) | `intake = pi`, `demand = theta <= pi`; the reserve grows by `pi - theta` per tick |

The two walls start at their stationary difference `(driveA - driveB) / (2 exchange)` and keep it;
their sum advances by `driveA + driveB` per tick. The substrate state here is the tick count; the
packet and the wall amplitudes enter through the readings. With the wall input supplied, the
record persists (`restExecution_persists`), so it has all six pillars
(`AdmittedExecution.six_pillars`).
-/

noncomputable section
namespace PMAction.RestExecution
open Matrix PersistenceMechanics PersistenceMechanics.PillarNecessity PMSubstrate.E8Values

/-- What the walls supply (Protocol). Open: PMAction TODO, wall and wire inputs. -/
structure WallInputs where
  exchange : ℝ
  exchange_pos : 0 < exchange
  exchange_le_half : exchange ≤ 1 / 2
  driveA : ℝ
  driveB : ℝ
  different : driveB < driveA

/-- **The update supplies its mode's phase.** If one tick multiplies the occupied mode by
`exp(-i theta)`, then `t` ticks multiply it by `exp(-i theta t)`: the intake per tick is the
eigenphase `theta`: the mode's demand per tick. Capacity compares it with the line's budget. -/
theorem mode_phase_advance {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ)
    (v : ι → ℂ) (θ : ℝ) (h : U *ᵥ v = Complex.exp (-(θ : ℂ) * Complex.I) • v) (t : ℕ) :
    (U ^ t) *ᵥ v = Complex.exp (-((θ * t : ℝ) : ℂ) * Complex.I) • v := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul,
      ← Complex.exp_add]
    congr 1
    push_cast
    ring_nf

/-- The electron's eigenphase: one event, `1/Delta` per tick (`OccupancyCost.cost_oneEvent`). -/
theorem electron_phase : PMSubstrate.OccupancyCost.massEvents (1 / (Delta : ℝ)) = 1 := by
  rw [PMSubstrate.OccupancyCost.massEvents_eq, Delta_eq]; norm_num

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

/-- The reading at tick `t`. -/
def trace (w : WallInputs) (θ : ℝ) (t : ℕ) : State ℝ :=
  ⟨(t : ℝ) * (Real.pi - θ), 0, θ, ((t : ℝ) * (w.driveA + w.driveB) + gap w) / 2,
    ((t : ℝ) * (w.driveA + w.driveB) - gap w) / 2, 1⟩

/-- The read model of the record at rest. -/
def model (w : WallInputs) (θ : ℝ) (hθ : 0 < θ) (hπ : θ ≤ Real.pi) : Model ℝ where
  trace := trace w θ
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
  recordBound := θ
  mapGain := 1
  mapGain_nonneg := by norm_num
  mapGain_le_one := le_rfl
  drift := θ
  drift_pos := hθ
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
theorem restExecution_persists (w : WallInputs) (θ : ℝ) (hθ : 0 < θ) (hπ : θ ≤ Real.pi) : Persists (model w θ hθ hπ) := by
  constructor
  · intro t delta hd
    have hb : |delta| < 1 / 2 := by simpa [model, Real.norm_eq_abs] using hd
    obtain ⟨hl, hu⟩ := abs_lt.mp hb
    have hg := gap_pos w
    dsimp only [Viable, perturb, model, trace]
    refine ⟨mul_nonneg (Nat.cast_nonneg t) (by linarith), ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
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
def restExecution (w : WallInputs) (θ : ℝ) (hθ : 0 < θ) (hπ : θ ≤ Real.pi) : AdmittedExecution ℝ where
  Sub := ℕ
  tick := fun n => n + 1
  start := 0
  read := trace w θ
  model := model w θ hθ hπ
  reads_trace := by intro t; rw [ticks]; rfl

theorem restExecution_six_pillars (w : WallInputs) (θ : ℝ) (hθ : 0 < θ) (hπ : θ ≤ Real.pi) :
    Capacity (model w θ hθ hπ) ∧ Margin (model w θ hθ hπ) ∧ Map (model w θ hθ hπ) ∧ Protocol (model w θ hθ hπ) ∧
      Toll (model w θ hθ hπ) ∧ Governor (model w θ hθ hπ) :=
  (restExecution w θ hθ hπ).six_pillars (restExecution_persists w θ hθ hπ)

end PMAction.RestExecution
