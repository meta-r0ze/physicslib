import PersistenceMechanics.Execution.AdmittedExecution
import PersistenceMechanics.UnitaryPillars
import E8Substrate.OccupancyCost

/-!
# The record at rest as an admitted execution

The first instance of `AdmittedExecution` (E8Action OVERVIEW, "Execution"): a record that sits on its
site (a pure time step, no spatial motion), read pillar by pillar.

| Pillar | Reading | Here |
| --- | --- | --- |
| Toll | one tick: the update is discrete | `tollFloor = 1` |
| Governor | the amplitude norm; the update's factors are unitary (`ConfinedCarrier.axisStep_unitary`, `AlignedRootWalk.walk_unitary`), so the gain is 1 (`UnitaryPillars.feedback_governor`) | `gain = 1`, norm 1 |
| Map | the held reference phase; drift the mode's eigenphase `theta` per tick (from the update); tolerance `pi`, the principal phase branch (the range the flag readout tells apart, `ModeRecord.principal_range`); the gain must cover the drift, `theta <= mapGain * pi` (`map_gain_covers`, `PillarNecessity.drift_le_gain_bound`) | `mapGain = 1`, `drift = theta`, `recordBound = pi` |
| Margin | displacement from the site in link units; the viable cell is the interior of the positions read as the record's own site. It is the same for every readout that respects lattice translation, reflection (Closure) and reads a site from one cell (`SiteReadout.site_cell`); `round` is one (`viable_is_site_cell`) | `viable = (-1/2, 1/2)`, radius `1/2` |
| Protocol | the two walls as a `UnitaryPillars.UnitaryProtocol`: unequal drives, coupling, locked ratio | an input `p` with `p.Coherent`; at rest `RestProtocol.actualRestProtocol` (the pair first-wall `beta = +1` / reference site 0 of `ReferenceDetuning.Hw d 0`, coupled by the hop; `rest_record_persists`); in motion `MovingRecord.movingProtocol` (coherent iff the light mass `m != 0`) |
| Capacity | intake: the line's principal-phase budget, `pi` per tick (`AlignedRestPhase.line_phase_bound`; `pi * Delta` per refresh, KA `SectorPillarsCPG.lineIntake`); demand: the mode's eigenphase `theta` per tick, which the update advances (`ModeRecord.modeUpdate_mode`) | `intake = pi`, `demand = theta <= pi`; the reserve grows by `pi - theta` per tick |

The substrate state here is the tick count; `RestProtocol.restRecord` is the same execution on the
clock and the occupied amplitude, with feedback read from the amplitude norm. Given a coherent unitary wall Protocol, the record persists (`restExecution_persists`), so
it has all six pillars (`AdmittedExecution.six_pillars`); Protocol there is the coupling `J != 0`.
-/

noncomputable section
namespace E8Action.Execution.RestExecution
open PersistenceMechanics.Execution
open Matrix PersistenceMechanics PersistenceMechanics.PillarNecessity E8Substrate.E8Values
open PersistenceMechanics.UnitaryPillars (UnitaryProtocol)

/-- The electron's eigenphase: one event, `1/Delta` per tick (`OccupancyCost.cost_oneEvent`). -/
theorem electron_phase : E8Substrate.OccupancyCost.massEvents (1 / (Delta : ℝ)) = 1 := by
  rw [E8Substrate.OccupancyCost.massEvents_eq, Delta_eq]; norm_num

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

/-! ### The site cell from the readout's symmetries

`viable_is_site_cell` reads a displacement with `round`. That choice is not needed. Any site readout
that respects the lattice translation (`shift`), the reflection through the site away from the
ties (`reflect`; Closure: no preferred direction), and reads each site from one connected cell
(`cell`) has the same viable cell (`site_cell`). -/

/-- A readout of which site a displacement is read as. -/
structure SiteReadout where
  r : ℝ → ℤ
  shift : ∀ x, r (x + 1) = r x + 1
  reflect : ∀ x : ℝ, (∀ n : ℤ, x ≠ n + 1 / 2) → r (-x) = -r x
  cell : (r ⁻¹' {0}).OrdConnected

namespace SiteReadout

/-- `round` is such a readout. -/
def nearest : SiteReadout where
  r := round
  shift x := round_add_one x
  reflect x h := by
    rw [round_eq, round_eq, Int.floor_eq_iff]
    have a := Int.floor_le (x + 1 / 2)
    have b := Int.lt_floor_add_one (x + 1 / 2)
    have c : (⌊x + 1 / 2⌋ : ℝ) ≠ x + 1 / 2 := fun e => h (⌊x + 1 / 2⌋ - 1) (by push_cast; linarith)
    have d := lt_of_le_of_ne a c
    push_cast
    constructor <;> linarith
  cell := by
    have h : (round ⁻¹' {0} : Set ℝ) = Set.Ico (-1 / 2) (1 / 2) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ico, round_eq, Int.floor_eq_zero_iff]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [h]; exact Set.ordConnected_Ico

variable (R : SiteReadout)

lemma shift_nat (x : ℝ) (n : ℕ) : R.r (x + n) = R.r x + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [← add_assoc, R.shift, ih]
    ring

lemma sub_int (x : ℝ) (n : ℤ) : R.r (x - n) = R.r x - n := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · have h := R.shift_nat (x - m) m
    simp only [sub_add_cancel] at h
    simp only [Int.cast_natCast]
    linarith
  · have h := R.shift_nat x m
    simp only [Int.cast_neg, Int.cast_natCast, sub_neg_eq_add]
    exact h

lemma mem_iff (x : ℝ) : x ∈ R.r ⁻¹' {0} ↔ R.r x = 0 := by simp

lemma no_unit_gap {p q : ℝ} (hp : R.r p = 0) (hq : R.r q = 0) (hpq : p + 1 ≤ q) : False := by
  have hm : p + 1 ∈ R.r ⁻¹' {0} :=
    R.cell.out ((R.mem_iff p).2 hp) ((R.mem_iff q).2 hq) ⟨by linarith, hpq⟩
  rw [R.mem_iff, R.shift, hp] at hm
  norm_num at hm

lemma not_half {x : ℝ} {m : ℤ} (h1 : (m : ℝ) < x - 1 / 2) (h2 : x - 1 / 2 < m + 1) :
    ∀ n : ℤ, x ≠ n + 1 / 2 := by
  intro n hn
  have a : (m : ℝ) < n := by linarith
  have b : (n : ℝ) < m + 1 := by linarith
  have a' : m < n := by exact_mod_cast a
  have b' : n < m + 1 := by exact_mod_cast b
  omega

lemma zero : R.r 0 = 0 := by
  have h := R.reflect 0 (SiteReadout.not_half (m := -1) (by norm_num) (by norm_num))
  rw [neg_zero] at h
  omega

/-- The open half-link around the site is read as the site. -/
lemma inner {x : ℝ} (hx : |x| < 1 / 2) : R.r x = 0 := by
  obtain ⟨h1, h2⟩ := abs_lt.mp hx
  by_cases h0 : x = 0
  · rw [h0]; exact R.zero
  obtain ⟨n, hn⟩ : ∃ n, R.r x = n := ⟨_, rfl⟩
  have hrefl := R.reflect x (SiteReadout.not_half (m := -1) (by push_cast; linarith) (by push_cast; linarith))
  have ha : R.r (x - n) = 0 := by rw [R.sub_int, hn, sub_self]
  have hb : R.r (-x - ((-n : ℤ) : ℝ)) = 0 := by rw [R.sub_int, hrefl, hn]; ring
  have hb' : -x - ((-n : ℤ) : ℝ) = n - x := by push_cast; ring
  rw [hb'] at hb
  by_contra hne
  rw [hn] at hne
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hn1 : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    exact R.no_unit_gap hb ha (by linarith)
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    exact R.no_unit_gap ha hb (by linarith)

/-- Nothing past half a link is read as the site. -/
lemma outer {y : ℝ} (hy : R.r y = 0) : |y| ≤ 1 / 2 := by
  rw [abs_le]
  constructor <;> by_contra hc <;> rw [not_le] at hc
  · by_cases h1 : y ≤ -1
    · exact R.no_unit_gap hy R.zero (by linarith)
    · have hr := R.reflect y (SiteReadout.not_half (m := -2) (by push_cast; linarith) (by push_cast; linarith))
      rw [hy, neg_zero] at hr
      exact R.no_unit_gap hy hr (by linarith)
  · by_cases h1 : 1 ≤ y
    · exact R.no_unit_gap R.zero hy (by linarith)
    · have hr := R.reflect y (SiteReadout.not_half (m := 0) (by push_cast; linarith) (by push_cast; linarith))
      rw [hy, neg_zero] at hr
      exact R.no_unit_gap hr hy (by linarith)

/-- **The viable cell is forced by the readout's symmetries**: for every site readout, the interior
of the positions read as the site is the open half-link `(-1/2, 1/2)`. -/
theorem site_cell : interior (R.r ⁻¹' {0}) = Set.Ioo (-1 / 2 : ℝ) (1 / 2) := by
  apply le_antisymm
  · have hsub : R.r ⁻¹' {0} ⊆ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
      intro y hy
      have h := abs_le.mp (R.outer ((R.mem_iff y).1 hy))
      exact ⟨by linarith [h.1], h.2⟩
    exact (interior_mono hsub).trans interior_Icc.subset
  · apply interior_maximal _ isOpen_Ioo
    intro x hx
    exact (R.mem_iff x).2 (R.inner (abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩))

end SiteReadout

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

end E8Action.Execution.RestExecution
