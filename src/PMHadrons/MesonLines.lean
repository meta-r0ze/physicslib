import PMHadrons.CompositeMasses
import PMHadrons.MesonMasses
import PMFermionConstants.RowRecord
import PMAction.Execution.DefectPrice
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Hadrons as lines: what a cell budget counts

At the physical tick one line holds at most `pi Delta` (about `135.09`) electron masses
(PMAction `ModeRecord.single_line_iff`); a mass `m` needs `lines m = ceil(m/(pi Delta))` lines
(FC `RowRecord.lines`). The hadron masses:

| Composite | Mass (electron units) | Lines | Cells in the ledger |
| --- | --- | --- | --- |
| `π⁰` | 264.1 .. 264.2 | 2 (`pion0_lines`) | `χ = 2` |
| `π⁺` | 273.1 .. 273.2 | 3 (`pionPlus_lines`) | `χ = 2` |
| `K⁺` | 966 .. 967 | 8 (`kaonPlus_lines`) | `σ + χ = 7` |
| `p`, `n` | 1836.15, 1838.68 | 14 (`proton_lines`, `neutron_lines`) | `Δ²` cone: 3 part lines + 11 binding lines (`nucleon_binding_lines`) |

**The cell budget is a full line plus its upkeep** (`cellBudget_split`): `α⁻¹ = pi Delta + u` with
`u = χ − 1/167 − 2/43 + toll + margin` between `1.947` and `1.948` (`upkeep_bounds`). So the meson
ledger `n α⁻¹ + residual` reads as `n` full lines (`n pi Delta`) plus an overhead `n u + residual`
carried by the binding. Where the overhead is positive (`π⁺`, `K⁺`) the lines are full, so it is
paid from cells of the binding's own (as the nucleon's is, `NucleonInterface`), one line more than
the ledger's cells; for `π⁰` the residual `−σχ` makes it negative and two lines are not full.
Leptons differ: their bindings fit their lines' slack (FC `RowRecord.muon_binding_holds`,
`tau_binding_holds`). One ledger cell is one minimal defect (`cell_is_minimal_defect`): its Capacity
is one line's largest booking per cycle and its upkeep the defect's other five terms. The charged
mesons are composites of full lines with one binding line of their own (`pionPlus_binding_holds`,
`kaonPlus_binding_holds`). `π⁰` is two lines, not full, whose binding (the two cells' upkeep,
`2u/Delta` per tick) fits their slack, with no cells of its own (`pion0_binding_holds`).
-/

noncomputable section
namespace PMHadrons.MesonLines
open PMFermionConstants.RowRecord

private theorem line_pos : (0 : ℝ) < Real.pi * (PMSubstrate.E8Values.Delta : ℝ) := by
  rw [PMSubstrate.E8Values.Delta_eq]; positivity

private theorem delta_real : (PMSubstrate.E8Values.Delta : ℝ) = 43 := by
  rw [PMSubstrate.E8Values.Delta_eq]; norm_num

/-- `lines m = n` from `n - 1 < m/(pi Delta) <= n`. -/
private theorem lines_eq {m : ℝ} (n : ℕ) (h1 : ((n : ℝ) - 1) * (Real.pi * 43) < m)
    (h2 : m ≤ (n : ℝ) * (Real.pi * 43)) (hn : 1 ≤ n) : lines m = n := by
  unfold lines
  rw [delta_real]
  have hp : (0 : ℝ) < Real.pi * 43 := by positivity
  apply le_antisymm
  · exact Nat.ceil_le.mpr (by rw [div_le_iff₀ hp]; exact h2)
  · have : ((n - 1 : ℕ) : ℝ) < m / (Real.pi * 43) := by
      rw [lt_div_iff₀ hp, Nat.cast_sub hn, Nat.cast_one]; exact h1
    have h := Nat.lt_ceil.mpr this
    omega

theorem pion0_lines : lines CompositeMasses.pion0 = 2 := by
  have h := CompositeMasses.pion0_value
  have hp1 := Real.pi_gt_d2; have hp2 := Real.pi_lt_d2
  exact lines_eq 2 (by push_cast; linarith [h.1]) (by push_cast; linarith [h.2]) (by norm_num)

theorem pionPlus_lines : lines CompositeMasses.pionPlus = 3 := by
  have h := CompositeMasses.pionPlus_value
  have hp1 := Real.pi_gt_d2; have hp2 := Real.pi_lt_d2
  exact lines_eq 3 (by push_cast; linarith [h.1]) (by push_cast; linarith [h.2]) (by norm_num)

theorem kaonPlus_lines : lines CompositeMasses.kaonPlus = 8 := by
  have h := CompositeMasses.kaonPlus_value
  have hp1 := Real.pi_gt_d2; have hp2 := Real.pi_lt_d2
  exact lines_eq 8 (by push_cast; linarith [h.1]) (by push_cast; linarith [h.2]) (by norm_num)

theorem proton_lines : lines CompositeMasses.proton = 14 := by
  have h := CompositeMasses.proton_value
  have hp1 := Real.pi_gt_d2; have hp2 := Real.pi_lt_d2
  exact lines_eq 14 (by push_cast; linarith [h.1]) (by push_cast; linarith [h.2]) (by norm_num)

theorem neutron_lines : lines CompositeMasses.neutron = 14 := by
  have h := CompositeMasses.neutron_value
  have hp1 := Real.pi_gt_d2; have hp2 := Real.pi_lt_d2
  exact lines_eq 14 (by push_cast; linarith [h.1]) (by push_cast; linarith [h.2]) (by norm_num)

/-- One cell's upkeep beyond its full line: `α⁻¹ - pi Delta`. -/
def upkeep : ℝ := PMSubstrate.geometricIndex - PMSubstrate.capacityTerm PMSubstrate.baseline

/-- **A cell budget is a full line plus its upkeep.** -/
theorem cellBudget_split :
    PMSubstrate.geometricIndex = Real.pi * (PMSubstrate.E8Values.Delta : ℝ) + upkeep := by
  unfold upkeep PMSubstrate.capacityTerm
  have h : ((PMSubstrate.E8Values.Delta : ℕ) : ℝ) = (PMSubstrate.E8Values.Delta : ℝ) := rfl
  rw [h]
  ring

theorem upkeep_bounds : 1.947 < upkeep ∧ upkeep < 1.948 := by
  have h : ((PMSubstrate.E8Values.Delta : ℕ) : ℝ) = 43 := by norm_num [PMSubstrate.baseline]
  unfold upkeep PMSubstrate.capacityTerm
  rw [PMSubstrate.geometricIndex_exact, h]
  constructor <;> linarith [Real.pi_pos]

/-- **One cell is one minimal defect.** A ledger cell's budget `α⁻¹` is the defect's six terms
(`PMSubstrate.impedance`): its Capacity `capacityTerm baseline = pi Delta` is one line's largest
booking per cycle (PMAction `DefectPrice.line_capacity`, which also equals the Barbier maximum,
`DefectPrice.capacity_two_ways`), and its upkeep is the defect's other five terms (Map `chi`,
Protocol, Governor, Toll, Margin). -/
theorem cell_is_minimal_defect :
    PMSubstrate.geometricIndex = PMSubstrate.capacityTerm PMSubstrate.baseline + upkeep ∧
    upkeep = PMSubstrate.mapTerm PMSubstrate.baseline + PMSubstrate.protocolTerm PMSubstrate.baseline +
      PMSubstrate.governorTerm PMSubstrate.baseline + PMSubstrate.tollTerm PMSubstrate.baseline +
      PMSubstrate.marginTerm PMSubstrate.baseline ∧
    IsGreatest {m : ℝ | ∃ E, 0 ≤ E ∧
        E * PMSubstrate.ClockScale.recordTick.electronUnits ≤ Real.pi ∧
        m = PMAction.Execution.DefectPrice.lineEvents E}
      (PMSubstrate.capacityTerm PMSubstrate.baseline) := by
  refine ⟨by unfold upkeep; ring, ?_, PMAction.Execution.DefectPrice.line_capacity⟩
  unfold upkeep PMSubstrate.geometricIndex PMSubstrate.impedance
  ring

/-! ## Mesons as composites of full lines

A charged meson's ledger cells are full lines (`cellBudget_split`); its overhead per tick is the rest
of its mass over `Delta`. With its cells' lines full there is no slack, so the binding pays the
overhead from one line of its own (`pi` per tick): `π⁺` is 2 + 1 lines, `K⁺` 7 + 1, as `lines` gives
(`pionPlus_lines`, `kaonPlus_lines`). The nucleon is 3 + 11 (`nucleon_binding_lines`). `π⁰` differs:
its residual `-sigma chi` leaves its two lines not full, so its binding fits their slack, as the
leptons' do. -/

/-- `π⁺`'s overhead per tick: its mass less two full lines, over `Delta`. -/
def pionPlusOverhead : ℝ :=
  (CompositeMasses.pionPlus - 2 * (Real.pi * (PMSubstrate.E8Values.Delta : ℝ))) /
    (PMSubstrate.E8Values.Delta : ℝ)

theorem pionPlusOverhead_nonneg : 0 ≤ pionPlusOverhead := by
  unfold pionPlusOverhead
  rw [delta_real]
  have h := CompositeMasses.pionPlus_value
  have hp := Real.pi_lt_d2
  refine div_nonneg ?_ (by norm_num)
  linarith [h.1]

theorem pionPlusOverhead_le : pionPlusOverhead ≤ Real.pi := by
  unfold pionPlusOverhead
  rw [delta_real, div_le_iff₀ (by norm_num)]
  have h := CompositeMasses.pionPlus_value
  have hp := Real.pi_gt_d2
  linarith [h.2]

/-- `K⁺`'s overhead per tick: its mass less seven full lines, over `Delta`. -/
def kaonPlusOverhead : ℝ :=
  (CompositeMasses.kaonPlus - 7 * (Real.pi * (PMSubstrate.E8Values.Delta : ℝ))) /
    (PMSubstrate.E8Values.Delta : ℝ)

theorem kaonPlusOverhead_nonneg : 0 ≤ kaonPlusOverhead := by
  unfold kaonPlusOverhead
  rw [delta_real]
  have h := CompositeMasses.kaonPlus_value
  have hp := Real.pi_lt_d2
  refine div_nonneg ?_ (by norm_num)
  linarith [h.1]

theorem kaonPlusOverhead_le : kaonPlusOverhead ≤ Real.pi := by
  unfold kaonPlusOverhead
  rw [delta_real, div_le_iff₀ (by norm_num)]
  have h := CompositeMasses.kaonPlus_value
  have hp := Real.pi_gt_d2
  linarith [h.2]

open PMAction.Execution PersistenceMechanics.Execution PMAction.Execution.MovingRecord in
/-- **`π⁺` as a composite:** two full lines and one binding line of its own. -/
theorem pionPlus_binding_holds {Q : Type*} [PersistenceMechanics.PillarNecessity.ProtocolReading Q]
    (q : Fin 2 → LightParams) (b : Q)
    (w : AdmittedExecution ℝ PersistenceMechanics.UnitaryPillars.UnitaryProtocol)
    (hb : PersistenceMechanics.PillarNecessity.ProtocolReading.Coherent b)
    (hq : ∀ i, lightEnergy (q i).ε (q i).m ≤ Real.pi * (PMSubstrate.E8Values.Delta : ℝ)) :
    let c := linesComposite (n := 1) q b w pionPlusOverhead pionPlusOverhead_nonneg Real.pi
    (∀ i, (c.part i).Persists) ∧
      PersistenceMechanics.PillarNecessity.ProtocolReading.Coherent c.binding ∧
      c.interface.overhead ≤ c.interface.capacity + c.slack ∧
      PersistenceMechanics.ImpedanceMatching.Admissible c.interface.incident c.interface.reserve
        c.interface.source c.interface.load :=
  lines_binding_holds q b w _ pionPlusOverhead_nonneg Real.pi Real.pi le_rfl hb hq
    (by rw [sub_self, mul_zero, add_zero]; exact pionPlusOverhead_le)

open PMAction.Execution PersistenceMechanics.Execution PMAction.Execution.MovingRecord in
/-- **`K⁺` as a composite:** seven full lines and one binding line of its own. -/
theorem kaonPlus_binding_holds {Q : Type*} [PersistenceMechanics.PillarNecessity.ProtocolReading Q]
    (q : Fin 7 → LightParams) (b : Q)
    (w : AdmittedExecution ℝ PersistenceMechanics.UnitaryPillars.UnitaryProtocol)
    (hb : PersistenceMechanics.PillarNecessity.ProtocolReading.Coherent b)
    (hq : ∀ i, lightEnergy (q i).ε (q i).m ≤ Real.pi * (PMSubstrate.E8Values.Delta : ℝ)) :
    let c := linesComposite (n := 6) q b w kaonPlusOverhead kaonPlusOverhead_nonneg Real.pi
    (∀ i, (c.part i).Persists) ∧
      PersistenceMechanics.PillarNecessity.ProtocolReading.Coherent c.binding ∧
      c.interface.overhead ≤ c.interface.capacity + c.slack ∧
      PersistenceMechanics.ImpedanceMatching.Admissible c.interface.incident c.interface.reserve
        c.interface.source c.interface.load :=
  lines_binding_holds q b w _ kaonPlusOverhead_nonneg Real.pi Real.pi le_rfl hb hq
    (by rw [sub_self, mul_zero, add_zero]; exact kaonPlusOverhead_le)

/-- `π⁰`'s overhead per tick: the two cells' upkeep (the binding's work, `cell_is_minimal_defect`)
over `Delta`. -/
def pion0Overhead : ℝ := 2 * upkeep / (PMSubstrate.E8Values.Delta : ℝ)

theorem pion0Overhead_nonneg : 0 ≤ pion0Overhead := by
  unfold pion0Overhead
  rw [delta_real]
  have h := upkeep_bounds
  exact div_nonneg (by linarith [h.1]) (by norm_num)

/-- Each of `π⁰`'s two lines carries half its mass: phase `pion0/(2 Delta)` per tick. -/
def pion0Beta : ℝ := CompositeMasses.pion0 / (2 * (PMSubstrate.E8Values.Delta : ℝ))

theorem pion0Beta_le : pion0Beta ≤ Real.pi := by
  unfold pion0Beta
  rw [delta_real, div_le_iff₀ (by norm_num)]
  have h := CompositeMasses.pion0_value
  have hp := Real.pi_gt_d2
  linarith [h.2]

private theorem pion0_eq : CompositeMasses.pion0 = 2 * (Real.pi * 43 + upkeep) - 10 + 1 / 14 := by
  unfold CompositeMasses.pion0
  rw [PMSubstrate.E8Values.chi_eq, PMSubstrate.E8Values.sigma_eq, PMSubstrate.E8Values.nu_eq,
    cellBudget_split, delta_real]
  norm_num

/-- **`π⁰`'s binding fits its lines' slack**: the two cells' upkeep is at most `2(pi - beta)`. -/
theorem pion0_fit : pion0Overhead ≤ 0 + (((1 : ℕ) : ℝ) + 1) * (Real.pi - pion0Beta) := by
  unfold pion0Overhead pion0Beta
  rw [pion0_eq, delta_real]
  have h := upkeep_bounds
  push_cast
  linarith [h.2]

open PMAction.Execution PersistenceMechanics.Execution PMAction.Execution.MovingRecord in
/-- **`π⁰` as a composite:** two lines, not full, and a binding paid from their slack (no cells of
its own), as the leptons' are. -/
theorem pion0_binding_holds {Q : Type*} [PersistenceMechanics.PillarNecessity.ProtocolReading Q]
    (q : Fin 2 → LightParams) (b : Q)
    (w : AdmittedExecution ℝ PersistenceMechanics.UnitaryPillars.UnitaryProtocol)
    (hb : PersistenceMechanics.PillarNecessity.ProtocolReading.Coherent b)
    (hq : ∀ i, lightEnergy (q i).ε (q i).m ≤ pion0Beta * (PMSubstrate.E8Values.Delta : ℝ)) :
    let c := linesComposite (n := 1) q b w pion0Overhead pion0Overhead_nonneg 0
    (∀ i, (c.part i).Persists) ∧
      PersistenceMechanics.PillarNecessity.ProtocolReading.Coherent c.binding ∧
      c.interface.overhead ≤ c.interface.capacity + c.slack ∧
      PersistenceMechanics.ImpedanceMatching.Admissible c.interface.incident c.interface.reserve
        c.interface.source c.interface.load :=
  lines_binding_holds q b w _ pion0Overhead_nonneg 0 pion0Beta pion0Beta_le hb hq pion0_fit

/-- **The nucleon's line count two ways.** Its interface carries the cone's phase `Delta` per tick;
three part lines leave at most `3 pi` of slack, so the binding needs `ceil((Delta - 3 pi)/pi) = 11`
lines of its own (`NucleonInterface.nucleon_binding_capacity`): `3 + 11 = 14`, the line count of
its mass (`proton_lines`). The 14 lines count occupation (the mass phase, `⌈13.59⌉`); reservation
by encoding is at least 3 part + 9 spin + binding levels
(`CapacityPartitioning.capacity_of_levels`, `PairSubRecord.held_states_need_levels`). -/
theorem nucleon_binding_lines :
    ⌈((PMSubstrate.E8Values.Delta : ℝ) - 3 * Real.pi) / Real.pi⌉₊ = 11 ∧
      3 + 11 = lines CompositeMasses.proton := by
  refine ⟨?_, by rw [proton_lines]⟩
  rw [delta_real]
  have hp1 := Real.pi_gt_d2
  have hp2 := Real.pi_lt_d2
  have hp : 0 < Real.pi := Real.pi_pos
  apply le_antisymm
  · apply Nat.ceil_le.mpr
    rw [div_le_iff₀ hp]
    push_cast
    linarith
  · have h : ((10 : ℕ) : ℝ) < (43 - 3 * Real.pi) / Real.pi := by
      rw [lt_div_iff₀ hp]
      push_cast
      linarith
    have := Nat.lt_ceil.mpr h
    omega

/-! ## One rule for a held state: contact share or a new line

A held state (a pair's spin orientation on one colour state, PMAction `PairSubRecord`) adds phase
`δ` to a composite of mass `m` in `n` lines. If it fits the lines' slack it adds no line: the
contact regime (PMAtoms `Hyperfine`; an atom's binding is far inside one line). If it does not, it
adds exactly one line: the line regime (`SpinFlip`). A meson's held states are 9 (a baryon's 3), so
they take whole lines whatever the slack (`PairSubRecord.held_states_need_levels`); this is why
π⁰'s ~6 `m_e` slack does not stop ρ⁰ − π⁰ at 9 lines. -/

/-- **A held state that fits the slack adds no line.** -/
theorem held_state_fits (m δ : ℝ) (n : ℕ) (hm : lines m = n) (hδ : 0 ≤ δ)
    (hfit : m + δ ≤ (n : ℝ) * (Real.pi * (PMSubstrate.E8Values.Delta : ℝ))) :
    lines (m + δ) = n := by
  apply le_antisymm
  · unfold lines
    exact Nat.ceil_le.mpr (by rw [div_le_iff₀ line_pos]; exact hfit)
  · rw [← hm]
    unfold lines
    exact Nat.ceil_mono (by gcongr; linarith)

/-- **A held state past the slack adds exactly one line** (when it is at most one line). -/
theorem held_state_new_line (m δ : ℝ) (n : ℕ)
    (hover : (n : ℝ) * (Real.pi * (PMSubstrate.E8Values.Delta : ℝ)) < m + δ)
    (hle : m + δ ≤ ((n : ℝ) + 1) * (Real.pi * (PMSubstrate.E8Values.Delta : ℝ))) :
    lines (m + δ) = n + 1 := by
  unfold lines
  apply le_antisymm
  · exact Nat.ceil_le.mpr (by rw [div_le_iff₀ line_pos]; push_cast; exact hle)
  · exact Nat.lt_ceil.mpr (by rw [lt_div_iff₀ line_pos]; exact hover)

end PMHadrons.MesonLines
