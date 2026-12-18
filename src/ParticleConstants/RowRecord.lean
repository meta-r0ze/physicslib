import ParticleSubstrate.RefreshCost
import ParticleConstants.UnitSubsumption
import ParticleConstants.RowTemplate
import E8Action.Execution.MovingRecord
import PersistenceMechanics.Execution.CompositeExecution
import E8Constants.LinkGapLaw
import E8Substrate.ClockScale
import Mathlib.Analysis.Real.Pi.Bounds
/-!
# Rows to records: line counts, and the electron's record

At the physical tick (`E8Substrate.ClockScale.recordTick`, `1/Delta` electron time units) one mode
record holds at most `pi Delta` (about 135) electron masses (`E8Action.Execution.ModeRecord.single_line_iff`).
A row of mass `m` (electron units) therefore needs at least `lines m = ceil(m/(pi Delta))` lines
(ParticleSubstrate `LineCount.electron_unit_line_count`):

| Row | Mass (electron units) | Lines |
| --- | --- | --- |
| e | 1 | 1 (`electron_lines`) |
| mu | 206.77 | 2 (`muon_lines`) |
| tau | 3477.37 | 26 (`tau_lines`) |

`electron_record_six_pillars`: the electron is one line. Its light record
(`E8Action.Execution.MovingRecord.lightRecord`) with light mass its row, at the physical tick, has all
six pillars while its energy stays within the line (`epsilon^2 + 1 <= (pi Delta)^2`).

## The muon as a composite of its coordinate lines

The muon is not one mode record. Its row is held provision less the unit, plus pillar terms
(`row_mu`): `sigma Delta - chi - pi chi + toll + margin`. The provision `sigma Delta` is `Delta`
events on each of `sigma = 5` coordinates (`LocalizationProvision.provision`); `Delta` events per
refresh is a phase of `1` per tick, inside one line. Read each coordinate as one line (a part), so
the coordinates stay separately readable. Then `muonComposite` is a `CompositeExecution` of five light
records at the physical tick, and its interface overhead per tick is the row's toll and margin over
`Delta` (`muonBinding`, `muonBinding_eq`), below `1/100` (`muonBinding_lt`).

`muon_binding_holds`: with each line within `2` per tick and a coherent binding, the muon's lines,
binding and interface hold with **no cells of its own** (interface capacity `0`): its binding is
paid from its lines' slack. Whether the muon persists is then its whole's question
(`muon_persists_iff`); it decays, so its whole is viable only until a handoff. The
nucleon cannot do this (Hadrons `NucleonInterface.nucleon_binding_capacity`: its overhead `Delta`
needs more than `10 pi` of its own). Readings: one coordinate per line; no incident flux.

**The binding Protocol** (`muon_stream_binding_holds`). The muon's lines share one owned boundary.
Its two orientation streams are coupled by the marker's reflection
(`ParticleSubstrate.WallRestPhase.StreamBinding`): with it one refresh reverses every port
(`refresh_reverses`, the spin double cover, priced `pi chi` per refresh,
`BoundaryInterface.streams_price`); without it every port returns (`no_marker_returns`). So the
binding is coherent exactly through that coupling, and its price is the row's Protocol term
`-pi chi`. Reading: the binding of a boundary-coupled row is its owned boundary's coupling (PM-5
Protocol 1). The tau has no closing branch, so no holonomy; its binding is its return coordination
(`tau_return_binding`, `PersistenceMechanics.ReturnCoordination.ReturnBinding`), whose saving is its
row's `-D`.

**The reference credit `-chi`** (`BoundaryCredits.credit_is_parent_metadata`): Reversible Encoding.
The lines' configuration is a reference value plus differences; the two boundary references are held
by the vacuum parent, so the muon keeps only differences and is credited `2 = chi`.
-/

noncomputable section
namespace ParticleConstants.RowRecord
open ParticleConstants.RowTemplate E8Action.Execution PersistenceMechanics.Execution E8Action.Execution.MovingRecord
open ParticleAction
open E8Substrate E8Substrate.E8Values SectorCurrency CorrectionsII BoundaryCredits BoundaryClosures

/-- Lines a row of mass `m` needs at the physical tick. -/
def lines (m : ℝ) : ℕ := ⌈m / (Real.pi * (E8Values.Delta : ℝ))⌉₊

private theorem line_pos : (0 : ℝ) < Real.pi * (E8Values.Delta : ℝ) := by
  rw [E8Values.Delta_eq]; positivity

private theorem delta_real : (E8Values.Delta : ℝ) = 43 := by
  rw [E8Values.Delta_eq]; norm_num

theorem electron_row : leptonRowValue .e = 1 := row_e

theorem electron_row_ne : leptonRowValue .e ≠ 0 := by
  rw [electron_row]; norm_num

theorem electron_lines : lines (leptonRowValue .e) = 1 := by
  have hp1 := Real.pi_gt_d2
  unfold lines
  rw [electron_row]
  apply le_antisymm
  · apply Nat.ceil_le.mpr
    rw [div_le_iff₀ line_pos, delta_real]
    push_cast
    linarith
  · show 0 < _
    exact Nat.ceil_pos.mpr (div_pos one_pos line_pos)

theorem muon_lines : lines (leptonRowValue .mu) = 2 := by
  have hb := row_bounds .mu
  norm_num [rowBounds] at hb
  have hp1 := Real.pi_gt_d2
  have hp2 := Real.pi_lt_d2
  unfold lines
  apply le_antisymm
  · apply Nat.ceil_le.mpr
    rw [div_le_iff₀ line_pos, delta_real]
    push_cast
    linarith [hb.2]
  · show 1 < _
    apply Nat.lt_ceil.mpr
    rw [lt_div_iff₀ line_pos, delta_real]
    push_cast
    linarith [hb.1]

theorem tau_lines : lines (leptonRowValue .tau) = 26 := by
  have hb := row_bounds .tau
  norm_num [rowBounds] at hb
  have hp1 := Real.pi_gt_d2
  have hp2 := Real.pi_lt_d2
  unfold lines
  apply le_antisymm
  · apply Nat.ceil_le.mpr
    rw [div_le_iff₀ line_pos, delta_real]
    push_cast
    linarith [hb.2]
  · show 25 < _
    apply Nat.lt_ceil.mpr
    rw [lt_div_iff₀ line_pos, delta_real]
    push_cast
    linarith [hb.1]

/-- **The electron's record has all six pillars.** Light mass its row (one electron mass), at the
physical tick, with energy within one line. -/
theorem electron_record_six_pillars (ε : ℝ) (hε : ε ≠ 0)
    (hfit : ε ^ 2 + 1 ≤ (Real.pi * (E8Values.Delta : ℝ)) ^ 2) :
    let r := (lightRecord ε (leptonRowValue .e) hε electron_row_ne
      ClockScale.recordTick.electronUnits ClockScale.recordTick.positive).model
    PersistenceMechanics.PillarNecessity.Capacity r ∧ PersistenceMechanics.PillarNecessity.Margin r ∧
      PersistenceMechanics.PillarNecessity.Map r ∧ PersistenceMechanics.PillarNecessity.Protocol r ∧
        PersistenceMechanics.PillarNecessity.Toll r ∧ PersistenceMechanics.PillarNecessity.Governor r := by
  have hle : lightEnergy ε (leptonRowValue .e) ≤ Real.pi * (E8Values.Delta : ℝ) := by
    unfold lightEnergy
    rw [electron_row]
    calc Real.sqrt (ε ^ 2 + 1 ^ 2) ≤ Real.sqrt ((Real.pi * (E8Values.Delta : ℝ)) ^ 2) :=
          Real.sqrt_le_sqrt (by linarith)
      _ = Real.pi * (E8Values.Delta : ℝ) := Real.sqrt_sq line_pos.le
  exact lightRecord_six_pillars ε _ hε electron_row_ne _ _ (ModeRecord.single_line_iff.mpr hle)

open Matrix ParticleSubstrate.RefreshCost E8Action E8Action.ConcreteFermion
  PersistenceMechanics.UnitaryPillars ClockScale in
/-- Exact rest-price test on an occupied serial eigenray. The observable
is the reserve used in one refresh. It agrees with the Tier Ladder unit
exactly at the unit phase. No assertion that a particular coin realizes
that eigenphase is needed for the price test. The floor is included in
the provision, so the extra is measured relative to the held point. -/
theorem serial_unit_iff (m : ℝ) (v : Sites → ℂ) (E : ℝ)
    (hn : 0 < CommonResponse.nsq v) (he : 0 < E) (hl : E ≤ Real.pi * (E8Values.Delta : ℝ))
    (p : UnitaryProtocol) (hp : p.Coherent)
    (hv : serialTick m 0 recordTick.electronUnits *ᵥ v =
      Complex.exp (((-(E * recordTick.electronUnits) : ℝ) : ℂ) * Complex.I) • v) :
    let τ := recordTick.electronUnits
    let step := fun s : ℕ × (Sites → ℂ) => (s.1 + 1, serialTick m 0 τ *ᵥ s.2)
    let remaining := (ModeRecord.modeRead v (E * τ) (step^[E8Values.Delta] (0,v))).reserve
    let P := leptonProvision 0
    (Coefficients.entry .lineCapacity).reading P = capacityTerm baseline ∧
    (Coefficients.entry .governor).reading P = 0 ∧
    UnitSubsumption.ElectronIsMarginFloor P (leptonRowValue .e - P) ∧
    ((Coefficients.entry .lineCapacity).reading P - remaining = leptonRowValue .e ↔
      E * τ = 1 / (E8Values.Delta : ℝ)) := by
  intro τ step remaining P
  have ht := (serial_record m 0 v E hn he hl p hp hv).1 E8Values.Delta
  have hr : remaining = (E8Values.Delta : ℝ) * (Real.pi - E * τ) :=
    (congrArg (fun s => s.reserve) ht).symm
  refine ⟨rfl, Coefficients.governor_price_reference P, ?_, ?_⟩
  · simp [UnitSubsumption.ElectronIsMarginFloor, electron_row, P, leptonProvision]
  · rw [Coefficients.capacity_reference, hr, electron_row, delta_real]
    constructor <;> intro h <;> linarith

/-! ## The muon -/

/-- The muon's interface overhead per tick: the row's toll and margin, over `Delta` (`muonBinding_eq`). -/
def muonBinding : ℝ :=
  (leptonRowValue .mu - ((sigma : ℝ) * Delta - chi - Real.pi * chi)) / Delta

theorem muonBinding_eq :
    muonBinding = (toll (sigma + chi) causalCoupling + margin (1 + (sigma : ℝ) * Delta)) / Delta := by
  have h : leptonRowValue .mu = _ := row_mu
  unfold muonBinding
  rw [h]
  ring

private theorem muon_terms :
    0 ≤ leptonRowValue .mu - ((sigma : ℝ) * Delta - chi - Real.pi * chi) ∧
      leptonRowValue .mu - ((sigma : ℝ) * Delta - chi - Real.pi * chi) < 43 / 100 := by
  have hb := row_bounds .mu
  norm_num [rowBounds] at hb
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  rw [sigma_eq, chi_eq, Delta_eq]
  push_cast
  constructor <;> linarith [hb.1, hb.2]

theorem muonBinding_nonneg : 0 ≤ muonBinding := by
  unfold muonBinding
  exact div_nonneg muon_terms.1 (by positivity)

theorem muonBinding_lt : muonBinding < 1 / 100 := by
  have hD : (Delta : ℝ) = 43 := by rw [Delta_eq]; norm_num
  have h := muon_terms.2
  unfold muonBinding
  rw [hD] at h ⊢
  rw [div_lt_iff₀ (by norm_num)]
  linarith

/-- **The muon**: five coordinate lines (light records at the physical tick), a binding `b`, and an
interface with overhead `muonBinding`, no cells of its own and no incident flux. -/
def muonComposite {Q : Type*} (q : Fin 5 → LightParams) (b : Q)
    (w : AdmittedExecution ℝ PersistenceMechanics.UnitaryPillars.UnitaryProtocol) :
    CompositeExecution ℝ PersistenceMechanics.UnitaryPillars.UnitaryProtocol Q 5 (Fin 5) where
  part i := (q i).record ClockScale.recordTick.electronUnits ClockScale.recordTick.positive
  binding := b
  whole := w
  interface :=
    { overhead := muonBinding
      overhead_nonneg := muonBinding_nonneg
      capacity := 0
      label := id
      ref := 0
      incident := 0
      reserve := 0
      source := 1
      load := 1 }

/-- **The muon's lines and binding hold with no cells of its own**: each coordinate line within `2`
per tick and a coherent binding; the overhead is paid from the lines' slack. Everything in
`CompositeExecution.Persists` but the whole (the muon decays: its whole is viable only until the
handoff, Decay `MuonTransition`). -/
theorem muon_binding_holds {Q : Type*} [PersistenceMechanics.PillarNecessity.ProtocolReading Q]
    (q : Fin 5 → LightParams) (b : Q)
    (w : AdmittedExecution ℝ PersistenceMechanics.UnitaryPillars.UnitaryProtocol)
    (hb : PersistenceMechanics.PillarNecessity.ProtocolReading.Coherent b)
    (hq : ∀ i, lightEnergy (q i).ε (q i).m ≤ 2 * (E8Values.Delta : ℝ)) :
    (∀ i, ((muonComposite q b w).part i).Persists) ∧
      PersistenceMechanics.PillarNecessity.ProtocolReading.Coherent (muonComposite q b w).binding ∧
      (muonComposite q b w).interface.overhead ≤
        (muonComposite q b w).interface.capacity + (muonComposite q b w).slack ∧
      PersistenceMechanics.ImpedanceMatching.Admissible (muonComposite q b w).interface.incident
        (muonComposite q b w).interface.reserve (muonComposite q b w).interface.source
        (muonComposite q b w).interface.load := by
  have hD : (0 : ℝ) < (E8Values.Delta : ℝ) := by rw [E8Values.Delta_eq]; norm_num
  have hp1 := Real.pi_gt_d2
  have hphase : ∀ i, lightEnergy (q i).ε (q i).m * ClockScale.recordTick.electronUnits ≤ 2 := by
    intro i
    show lightEnergy (q i).ε (q i).m * (1 / (E8Values.Delta : ℝ)) ≤ 2
    rw [mul_one_div, div_le_iff₀ hD]
    exact hq i
  have hpart : ∀ i, ((muonComposite q b w).part i).Persists := fun i =>
    E8Action.Execution.RestExecution.restExecution_persists _
      (movingProtocol_coherent (q i).ε (q i).m _ (q i).hε _ _ (q i).hm) _ _
      (by linarith [hphase i])
  have hslack : 1 / 100 ≤ (muonComposite q b w).slack := by
    unfold CompositeExecution.slack
    have hterm : ∀ i : Fin 5, (1 : ℝ) / 100 / 5 ≤
        ((muonComposite q b w).part i).model.intake - ((muonComposite q b w).part i).model.demand := by
      intro i
      show (1 : ℝ) / 100 / 5 ≤
        Real.pi - lightEnergy (q i).ε (q i).m * ClockScale.recordTick.electronUnits
      linarith [hphase i]
    calc (1 : ℝ) / 100 = ∑ _i : Fin 5, (1 : ℝ) / 100 / 5 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
      _ ≤ _ := Finset.sum_le_sum fun i _ => hterm i
  refine ⟨hpart, hb, ?_, ?_⟩
  · show muonBinding ≤ 0 + _
    linarith [muonBinding_lt]
  · show PersistenceMechanics.ImpedanceMatching.reflected 0 1 1 ≤ 0
    unfold PersistenceMechanics.ImpedanceMatching.reflected
    simp

/-- **The muon's binding is its boundary's stream coupling.** With the one-marker binding
(coherent, `ParticleSubstrate.WallRestPhase.one_marker_binding_coherent`) the muon's lines, binding and
interface hold; no coherence is assumed. -/
theorem muon_stream_binding_holds (q : Fin 5 → LightParams)
    (w : AdmittedExecution ℝ PersistenceMechanics.UnitaryPillars.UnitaryProtocol)
    (hq : ∀ i, lightEnergy (q i).ε (q i).m ≤ 2 * (E8Values.Delta : ℝ)) :
    let b := ParticleSubstrate.WallRestPhase.StreamBinding.mk (ParticleSubstrate.RestWorkload.arcMarkers 43)
    (∀ i, ((muonComposite q b w).part i).Persists) ∧
      PersistenceMechanics.PillarNecessity.ProtocolReading.Coherent (muonComposite q b w).binding ∧
      (muonComposite q b w).interface.overhead ≤
        (muonComposite q b w).interface.capacity + (muonComposite q b w).slack ∧
      PersistenceMechanics.ImpedanceMatching.Admissible (muonComposite q b w).interface.incident
        (muonComposite q b w).interface.reserve (muonComposite q b w).interface.source
        (muonComposite q b w).interface.load :=
  muon_binding_holds q _ w ParticleSubstrate.WallRestPhase.one_marker_binding_coherent hq

/-- The muon composite persists exactly when its whole does (`muon_binding_holds`). -/
theorem muon_persists_iff {Q : Type*} [PersistenceMechanics.PillarNecessity.ProtocolReading Q]
    (q : Fin 5 → LightParams) (b : Q)
    (w : AdmittedExecution ℝ PersistenceMechanics.UnitaryPillars.UnitaryProtocol)
    (hb : PersistenceMechanics.PillarNecessity.ProtocolReading.Coherent b)
    (hq : ∀ i, lightEnergy (q i).ε (q i).m ≤ 2 * (E8Values.Delta : ℝ)) :
    (muonComposite q b w).Persists ↔ w.Persists := by
  obtain ⟨h1, h2, h3, h4⟩ := muon_binding_holds q b w hb hq
  exact ⟨fun hp => hp.2.2.2.2, fun hw => ⟨h1, h2, h3, h4, hw⟩⟩

/-! ## The general row composite, and the tau

A row above one line is a composite of lines at the physical tick whose binding overhead (the row's
toll and margin, per tick) is paid from the lines' slack. `linesComposite`, `lines_binding_holds`:
with every line within `beta` per tick (`beta <= pi`) and an overhead at most
`(n + 1)(pi - beta)`, the lines, binding and interface hold with no cells of its own.

The tau: its row is `chi Delta^2 - sigma Delta - chi - D + toll + margin` (`row_tau`). The carried
suppression `chi sigma Delta` leaves the two area coordinates (`chi Delta^2`) less `sigma Delta`:
about `1741` events each, thirteen lines each, `26` lines in all, the minimum (`tau_lines`). Its
overhead per tick is the row's two tolls and margin over `Delta` (`tauBinding`), under `1/100`
(`tauBinding_lt`); `tau_binding_holds` with each line within `3.14` per tick. Like the muon, it
decays: whether it persists is its whole's question (`tau_persists_iff`). -/

/-- A row composite: `n + 1` lines at the physical tick, a binding, a whole, and an interface with
overhead `ov`, own capacity `cap` per tick (the binding's own lines; `0` for the leptons) and no
incident flux. -/
def linesComposite {Q : Type*} {n : ℕ} (q : Fin (n + 1) → LightParams) (b : Q)
    (w : AdmittedExecution ℝ PersistenceMechanics.UnitaryPillars.UnitaryProtocol) (ov : ℝ)
    (hov : 0 ≤ ov) (cap : ℝ) :
    CompositeExecution ℝ PersistenceMechanics.UnitaryPillars.UnitaryProtocol Q (n + 1) (Fin (n + 1)) where
  part i := (q i).record ClockScale.recordTick.electronUnits ClockScale.recordTick.positive
  binding := b
  whole := w
  interface :=
    { overhead := ov
      overhead_nonneg := hov
      capacity := cap
      label := id
      ref := 0
      incident := 0
      reserve := 0
      source := 1
      load := 1 }

/-- **A row composite's lines, binding and interface hold** when every line is within `beta <= pi`
per tick and the overhead fits the own capacity plus the slack `(n + 1)(pi - beta)`. -/
theorem lines_binding_holds {Q : Type*} [PersistenceMechanics.PillarNecessity.ProtocolReading Q]
    {n : ℕ} (q : Fin (n + 1) → LightParams) (b : Q)
    (w : AdmittedExecution ℝ PersistenceMechanics.UnitaryPillars.UnitaryProtocol) (ov : ℝ)
    (hov : 0 ≤ ov) (cap : ℝ) (β : ℝ) (hβ : β ≤ Real.pi)
    (hb : PersistenceMechanics.PillarNecessity.ProtocolReading.Coherent b)
    (hq : ∀ i, lightEnergy (q i).ε (q i).m ≤ β * (E8Values.Delta : ℝ))
    (hfit : ov ≤ cap + ((n : ℝ) + 1) * (Real.pi - β)) :
    (∀ i, ((linesComposite q b w ov hov cap).part i).Persists) ∧
      PersistenceMechanics.PillarNecessity.ProtocolReading.Coherent
        (linesComposite q b w ov hov cap).binding ∧
      (linesComposite q b w ov hov cap).interface.overhead ≤
        (linesComposite q b w ov hov cap).interface.capacity + (linesComposite q b w ov hov cap).slack ∧
      PersistenceMechanics.ImpedanceMatching.Admissible
        (linesComposite q b w ov hov cap).interface.incident
        (linesComposite q b w ov hov cap).interface.reserve
        (linesComposite q b w ov hov cap).interface.source
        (linesComposite q b w ov hov cap).interface.load := by
  have hD : (0 : ℝ) < (E8Values.Delta : ℝ) := by rw [E8Values.Delta_eq]; norm_num
  have hphase : ∀ i, lightEnergy (q i).ε (q i).m * ClockScale.recordTick.electronUnits ≤ β := by
    intro i
    show lightEnergy (q i).ε (q i).m * (1 / (E8Values.Delta : ℝ)) ≤ β
    rw [mul_one_div, div_le_iff₀ hD]
    exact hq i
  have hpart : ∀ i, ((linesComposite q b w ov hov cap).part i).Persists := fun i =>
    E8Action.Execution.RestExecution.restExecution_persists _
      (movingProtocol_coherent (q i).ε (q i).m _ (q i).hε _ _ (q i).hm) _ _
      (le_trans (hphase i) hβ)
  have hslack : ((n : ℝ) + 1) * (Real.pi - β) ≤ (linesComposite q b w ov hov cap).slack := by
    unfold CompositeExecution.slack
    have hterm : ∀ i : Fin (n + 1), Real.pi - β ≤
        ((linesComposite q b w ov hov cap).part i).model.intake -
          ((linesComposite q b w ov hov cap).part i).model.demand := by
      intro i
      show Real.pi - β ≤
        Real.pi - lightEnergy (q i).ε (q i).m * ClockScale.recordTick.electronUnits
      linarith [hphase i]
    calc ((n : ℝ) + 1) * (Real.pi - β) = ∑ _i : Fin (n + 1), (Real.pi - β) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
            Nat.cast_one]
      _ ≤ _ := Finset.sum_le_sum fun i _ => hterm i
  refine ⟨hpart, hb, ?_, ?_⟩
  · show ov ≤ cap + _
    linarith
  · show PersistenceMechanics.ImpedanceMatching.reflected 0 1 1 ≤ 0
    unfold PersistenceMechanics.ImpedanceMatching.reflected
    simp

/-- The tau's interface overhead per tick: the row's two tolls and margin, over `Delta`. -/
def tauBinding : ℝ :=
  (leptonRowValue .tau - ((chi : ℝ) * Delta ^ 2 - (sigma : ℝ) * Delta - chi - D)) / Delta

theorem tauBinding_eq :
    tauBinding = (toll (sigma + chi) causalCoupling + toll Delta causalCoupling +
      margin (1 + (sigma : ℝ) * Delta + chi * Delta ^ 2)) / Delta := by
  have h : leptonRowValue .tau = _ := row_tau
  unfold tauBinding
  rw [h]
  ring

private theorem tau_terms :
    0 ≤ leptonRowValue .tau - ((chi : ℝ) * Delta ^ 2 - (sigma : ℝ) * Delta - chi - D) ∧
      leptonRowValue .tau - ((chi : ℝ) * Delta ^ 2 - (sigma : ℝ) * Delta - chi - D) < 43 / 100 := by
  have hb := row_bounds .tau
  norm_num [rowBounds] at hb
  rw [sigma_eq, chi_eq, Delta_eq, D_eq]
  push_cast
  constructor <;> linarith [hb.1, hb.2]

theorem tauBinding_nonneg : 0 ≤ tauBinding := by
  unfold tauBinding
  exact div_nonneg tau_terms.1 (by positivity)

theorem tauBinding_lt : tauBinding < 1 / 100 := by
  have hD : (Delta : ℝ) = 43 := by rw [Delta_eq]; norm_num
  have h := tau_terms.2
  unfold tauBinding
  rw [hD] at h ⊢
  rw [div_lt_iff₀ (by norm_num)]
  linarith

/-- **The tau**: twenty-six lines (its two area coordinates, thirteen lines each), its binding paid
from their slack with no cells of its own, each line within `3.14` per tick. -/
theorem tau_binding_holds {Q : Type*} [PersistenceMechanics.PillarNecessity.ProtocolReading Q]
    (q : Fin 26 → LightParams) (b : Q)
    (w : AdmittedExecution ℝ PersistenceMechanics.UnitaryPillars.UnitaryProtocol)
    (hb : PersistenceMechanics.PillarNecessity.ProtocolReading.Coherent b)
    (hq : ∀ i, lightEnergy (q i).ε (q i).m ≤ 3.14 * (E8Values.Delta : ℝ)) :
    let c := linesComposite (n := 25) q b w tauBinding tauBinding_nonneg 0
    (∀ i, (c.part i).Persists) ∧
      PersistenceMechanics.PillarNecessity.ProtocolReading.Coherent c.binding ∧
      c.interface.overhead ≤ c.interface.capacity + c.slack ∧
      PersistenceMechanics.ImpedanceMatching.Admissible c.interface.incident c.interface.reserve
        c.interface.source c.interface.load :=
  lines_binding_holds q b w tauBinding tauBinding_nonneg 0 3.14 Real.pi_gt_d2.le hb hq
    (by have := tauBinding_lt; have := Real.pi_gt_d6; push_cast; linarith)

/-- **The tau's binding is its return coordination.** On the lattice some kept tau packet has
branches that all return exactly at the refresh (`ParticleConstants.MassHop.loop_within_refresh`): coordinating them
is a coherent `ReturnBinding`, which saves every return (`ReturnBinding.saves_all`). Its saving is
the row's Protocol term `-D` (`ParticleConstants.MassHop.third_return_coordination`). Reading: the binding of a row
with no closing branch is its return coordination (PM-1 Protocol). -/
theorem tau_return_binding :
    ∃ b : PersistenceMechanics.ReturnCoordination.ReturnBinding, b.refresh = 43 ∧ b.Coherent := by
  have h : ∃ p ∈ ParticleAction.MassHop.packets 2 (ParticleAction.MassHop.leptonL 1), ParticleAction.MassHop.hopsFrom 2 1 p ≠ [] ∧
      ∀ r ∈ ParticleAction.MassHop.hopsFrom 2 1 p, ParticleAction.MassHop.bestReturn 2 p r = 43 := by
    decide +kernel
  obtain ⟨p, -, hne, hall⟩ := h
  refine ⟨⟨(ParticleAction.MassHop.hopsFrom 2 1 p).map (ParticleAction.MassHop.bestReturn 2 p), 43⟩, rfl, ?_, ?_⟩
  · simpa using hne
  · intro r hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
    exact hall x hx

/-- **The tau's lines, binding and interface hold** with its return binding; no coherence is
assumed. -/
theorem tau_return_binding_holds (q : Fin 26 → LightParams)
    (w : AdmittedExecution ℝ PersistenceMechanics.UnitaryPillars.UnitaryProtocol)
    (hq : ∀ i, lightEnergy (q i).ε (q i).m ≤ 3.14 * (E8Values.Delta : ℝ)) :
    ∃ b : PersistenceMechanics.ReturnCoordination.ReturnBinding,
      let c := linesComposite (n := 25) q b w tauBinding tauBinding_nonneg 0
      (∀ i, (c.part i).Persists) ∧
        PersistenceMechanics.PillarNecessity.ProtocolReading.Coherent c.binding ∧
        c.interface.overhead ≤ c.interface.capacity + c.slack ∧
        PersistenceMechanics.ImpedanceMatching.Admissible c.interface.incident c.interface.reserve
          c.interface.source c.interface.load := by
  obtain ⟨b, -, hb⟩ := tau_return_binding
  exact ⟨b, tau_binding_holds q b w hb hq⟩

/-- The tau composite persists exactly when its whole does. -/
theorem tau_persists_iff {Q : Type*} [PersistenceMechanics.PillarNecessity.ProtocolReading Q]
    (q : Fin 26 → LightParams) (b : Q)
    (w : AdmittedExecution ℝ PersistenceMechanics.UnitaryPillars.UnitaryProtocol)
    (hb : PersistenceMechanics.PillarNecessity.ProtocolReading.Coherent b)
    (hq : ∀ i, lightEnergy (q i).ε (q i).m ≤ 3.14 * (E8Values.Delta : ℝ)) :
    (linesComposite (n := 25) q b w tauBinding tauBinding_nonneg 0).Persists ↔ w.Persists := by
  obtain ⟨h1, h2, h3, h4⟩ := tau_binding_holds q b w hb hq
  exact ⟨fun hp => hp.2.2.2.2, fun hw => ⟨h1, h2, h3, h4, hw⟩⟩

/-! ## The Higgs coupling of a row

A row's mass is the row times the electron unit, and the vacuum value is a fixed multiple of the
same unit (`ElectroweakE8.vev = vevRatio * me`), so a row's mass is proportional to `v`. Its coupling
modifier `kappa = (v/m) dm/dv` (`E8Constants.LinkGapLaw.kappa`) is then exactly `1` for every row
(`row_kappa`). The wall-gap laws of `LinkGapLaw` (`kappa_cost`, `kappa_amp`) belong to the wall/wire
mechanism, which no longer sets masses (the wire carries only mixing). -/

/-- **Every row has `kappa = 1`**: mass `(r/R) v` with `r` the row and `R = vevRatio`. -/
theorem row_kappa (r R v : ℝ) (hr : r ≠ 0) (hR : R ≠ 0) (hv : v ≠ 0) :
    E8Constants.LinkGapLaw.kappa v (r / R * v) (r / R) = 1 := by
  unfold E8Constants.LinkGapLaw.kappa
  field_simp

end ParticleConstants.RowRecord
