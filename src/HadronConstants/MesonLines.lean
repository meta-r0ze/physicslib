import HadronAction.InterfaceBilling
import HadronAction.PionExecution
import HadronConstants.CompositeMasses
import ParticleConstants.RowRecord
import E8Action.Execution.DefectPrice
import Mathlib.Analysis.Real.Pi.Bounds
import HadronSubstrate.Units

/-!
# Hadrons as lines: what a cell budget counts

At the physical tick one line holds at most `pi Delta` (about `135.09`) electron masses
(E8Action `ModeRecord.single_line_iff`); a mass `m` needs `lines m = ceil(m/(pi Delta))` lines
(FC `RowRecord.lines`). The hadron masses:

| Composite | Mass (electron units) | Lines | Cells in the ledger |
| --- | --- | --- | --- |
| `π⁰` | 264.1 .. 264.2 | 2 (`pion0_lines`) | `χ = 2` |
| `π⁺` | 273.1 .. 273.2 | 3 (`pionPlus_lines`) | `χ = 2` |
| `K⁺` | 966 .. 967 | 8 (`kaonPlus_lines`) | `σ + χ = 7` |
| `p`, `n` | 1836.15, 1838.68 | 14 (`proton_lines`, `neutron_lines`) | `Δ²` cone: 3 part lines + 11 binding lines (`nucleon_binding_lines`) |

**What the identities establish.** `cellBudget_split` is an algebraic decomposition into
one maximal line budget and the substrate's remaining terms. It does not select occupied
line phases. The charged-meson allocations propose saturated constituent lines and a separate
binding demand, but their theorems assume only upper bounds on arbitrary supplied modes.
For pi0, the constituent phase budgets exclude the separately booked upkeep; the identity
`pion0_phase_partition` avoids a second booking. None of these interface fits supplies the
whole's six-pillar execution or a complete equality between actual mode occupation and mass.
-/

noncomputable section
open HadronSubstrate
namespace HadronConstants.MesonLines
open ParticleConstants.RowRecord
open HadronSubstrate.Units

private theorem line_pos : (0 : ℝ) < Real.pi * (E8Substrate.E8Values.Delta : ℝ) := by
  rw [E8Substrate.E8Values.Delta_eq]; positivity

private theorem delta_real : (E8Substrate.E8Values.Delta : ℝ) = 43 := by
  rw [E8Substrate.E8Values.Delta_eq]; norm_num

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

/-! ## Mesons as composites of full lines

In the proposed charged-meson allocation, ledger cells are assigned full lines; its overhead per tick is the rest
of its mass over `Delta`. With its cells' lines full there is no slack, so the binding pays the
overhead from one line of its own (`pi` per tick): `π⁺` is 2 + 1 lines, `K⁺` 7 + 1, as `lines` gives
(`pionPlus_lines`, `kaonPlus_lines`). The nucleon is 3 + 11 (`nucleon_binding_lines`). `π⁰` differs:
its residual `-sigma chi` leaves its two lines not full, so its binding fits their slack, as the
leptons' do. -/

/-- `π⁺`'s overhead per tick: its mass less two full lines, over `Delta`. -/
def pionPlusOverhead : ℝ :=
  (CompositeMasses.pionPlus - 2 * (Real.pi * (E8Substrate.E8Values.Delta : ℝ))) /
    (E8Substrate.E8Values.Delta : ℝ)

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
  (CompositeMasses.kaonPlus - 7 * (Real.pi * (E8Substrate.E8Values.Delta : ℝ))) /
    (E8Substrate.E8Values.Delta : ℝ)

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

open E8Action.Execution PersistenceMechanics.Execution E8Action.Execution.MovingRecord in
/-- **`π⁺` as a composite:** two full lines and one binding line of its own. -/
theorem pionPlus_binding_holds {Q : Type*} [PersistenceMechanics.PillarNecessity.ProtocolReading Q]
    (q : Fin 2 → LightParams) (b : Q)
    (w : AdmittedExecution ℝ PersistenceMechanics.UnitaryPillars.UnitaryProtocol)
    (hb : PersistenceMechanics.PillarNecessity.ProtocolReading.Coherent b)
    (hq : ∀ i, lightEnergy (q i).ε (q i).m ≤ Real.pi * (E8Substrate.E8Values.Delta : ℝ)) :
    let c := linesComposite (n := 1) q b w pionPlusOverhead pionPlusOverhead_nonneg Real.pi
    (∀ i, (c.part i).Persists) ∧
      PersistenceMechanics.PillarNecessity.ProtocolReading.Coherent c.binding ∧
      c.interface.overhead ≤ c.interface.capacity + c.slack ∧
      PersistenceMechanics.ImpedanceMatching.Admissible c.interface.incident c.interface.reserve
        c.interface.source c.interface.load :=
  lines_binding_holds q b w _ pionPlusOverhead_nonneg Real.pi Real.pi le_rfl hb hq
    (by rw [sub_self, mul_zero, add_zero]; exact pionPlusOverhead_le)

open E8Action.Execution PersistenceMechanics.Execution E8Action.Execution.MovingRecord in
/-- **`K⁺` as a composite:** seven full lines and one binding line of its own. -/
theorem kaonPlus_binding_holds {Q : Type*} [PersistenceMechanics.PillarNecessity.ProtocolReading Q]
    (q : Fin 7 → LightParams) (b : Q)
    (w : AdmittedExecution ℝ PersistenceMechanics.UnitaryPillars.UnitaryProtocol)
    (hb : PersistenceMechanics.PillarNecessity.ProtocolReading.Coherent b)
    (hq : ∀ i, lightEnergy (q i).ε (q i).m ≤ Real.pi * (E8Substrate.E8Values.Delta : ℝ)) :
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
def pion0Overhead : ℝ := 2 * upkeep / (E8Substrate.E8Values.Delta : ℝ)

theorem pion0Overhead_nonneg : 0 ≤ pion0Overhead := by
  unfold pion0Overhead
  rw [delta_real]
  have h := upkeep_bounds
  exact div_nonneg (by linarith [h.1]) (by norm_num)

/-- Each of `π⁰`'s two lines carries half the mass after removing the separately booked upkeep.
The interface books `pion0Overhead`, so including it here again would double count it. -/
def pion0Beta : ℝ :=
  (CompositeMasses.pion0 - 2 * upkeep) / (2 * (E8Substrate.E8Values.Delta : ℝ))

/-- The constituent phase budgets and additional upkeep reproduce the proposed mass once. -/
theorem pion0_phase_partition :
    2 * pion0Beta + pion0Overhead =
      CompositeMasses.pion0 / (E8Substrate.E8Values.Delta : ℝ) := by
  unfold pion0Beta pion0Overhead
  ring

theorem pion0Beta_le : pion0Beta ≤ Real.pi := by
  unfold pion0Beta
  rw [delta_real, div_le_iff₀ (by norm_num)]
  have h := CompositeMasses.pion0_value
  have hp := Real.pi_gt_d2
  have hu := upkeep_bounds
  linarith [h.2, hu.1]

private theorem pion0_eq : CompositeMasses.pion0 = 2 * (Real.pi * 43 + upkeep) - 10 + 1 / 14 := by
  unfold CompositeMasses.pion0
  rw [CompositeTemplate.open_cells HadronAction.HadronForm.pion0_open]
  norm_num [CompositeTemplate.rest, CompositeTemplate.reference, CompositeTemplate.binding,
    CompositeTemplate.margin, CompositeTemplate.boundary, CompositeTemplate.proposed,
    HadronAction.HadronForm.pion0_open, HadronAction.HadronForm.lineParts_pion0,
    HadronAction.HadronForm.charged_switches.2.2.2.1, ChannelShares.unitShare,
    ChannelShares.quarkChannels, E8Substrate.E8Values.chi_eq, E8Substrate.E8Values.sigma_eq,
    cellBudget_split, delta_real]
  ring

/-- **`π⁰`'s binding fits its lines' slack**: the two cells' upkeep is at most `2(pi - beta)`. -/
theorem pion0_fit : pion0Overhead ≤ 0 + (((1 : ℕ) : ℝ) + 1) * (Real.pi - pion0Beta) := by
  unfold pion0Overhead pion0Beta
  rw [pion0_eq, delta_real]
  have h := upkeep_bounds
  push_cast
  linarith [h.2]

open E8Action.Execution PersistenceMechanics.Execution E8Action.Execution.MovingRecord in
/-- **`π⁰` as a composite:** two lines, not full, and a binding paid from their slack (no cells of
its own), as the leptons' are. -/
theorem pion0_binding_holds {Q : Type*} [PersistenceMechanics.PillarNecessity.ProtocolReading Q]
    (q : Fin 2 → LightParams) (b : Q)
    (w : AdmittedExecution ℝ PersistenceMechanics.UnitaryPillars.UnitaryProtocol)
    (hb : PersistenceMechanics.PillarNecessity.ProtocolReading.Coherent b)
    (hq : ∀ i, lightEnergy (q i).ε (q i).m ≤ pion0Beta * (E8Substrate.E8Values.Delta : ℝ)) :
    let c := linesComposite (n := 1) q b w pion0Overhead pion0Overhead_nonneg 0
    (∀ i, (c.part i).Persists) ∧
      PersistenceMechanics.PillarNecessity.ProtocolReading.Coherent c.binding ∧
      c.interface.overhead ≤ c.interface.capacity + c.slack ∧
      PersistenceMechanics.ImpedanceMatching.Admissible c.interface.incident c.interface.reserve
        c.interface.source c.interface.load :=
  lines_binding_holds q b w _ pion0Overhead_nonneg 0 pion0Beta pion0Beta_le hb hq pion0_fit

open E8Action.Execution PersistenceMechanics.Execution E8Action.Execution.MovingRecord in
/-- **`π⁰` as a composite with its derived binding:** the light open q q̄ binding
(`PionExecution.openPairBinding`, coupling `ChannelShares.unitShare`) is coherent, so the row no
longer takes a supplied binding. -/
theorem pion0_binding_holds_derived (q : Fin 2 → LightParams)
    (w : AdmittedExecution ℝ PersistenceMechanics.UnitaryPillars.UnitaryProtocol)
    (hq : ∀ i, lightEnergy (q i).ε (q i).m ≤ pion0Beta * (E8Substrate.E8Values.Delta : ℝ)) :
    let c := linesComposite (n := 1) q HadronAction.PionExecution.openPairBinding w
      pion0Overhead pion0Overhead_nonneg 0
    (∀ i, (c.part i).Persists) ∧
      PersistenceMechanics.PillarNecessity.ProtocolReading.Coherent c.binding ∧
      c.interface.overhead ≤ c.interface.capacity + c.slack ∧
      PersistenceMechanics.ImpedanceMatching.Admissible c.interface.incident c.interface.reserve
        c.interface.source c.interface.load :=
  pion0_binding_holds q _ w HadronAction.PionExecution.openPairBinding_coherent hq

/-- **The nucleon's line count two ways.** Its parts plus interface carry the total cone phase;
three one-line intake budgets support at most `3 pi` per tick, so the binding needs at least `ceil((Delta - 3 pi)/pi) = 11`
lines of its own capacity (`NucleonInterface.nucleon_binding_capacity`, under the total-phase
contract): `3 + 11 = 14`, the line count of its mass (`proton_lines`). The mass ceiling does
not partition independently reserved registers. Adding part, pair-spin and binding reservations
requires disjoint ownership, which encoding alone does not establish. -/
theorem nucleon_binding_lines :
    ⌈((E8Substrate.E8Values.Delta : ℝ) - 3 * Real.pi) / Real.pi⌉₊ = 11 ∧
      3 + 11 = lines CompositeMasses.proton := by
  rw [delta_real]
  exact ⟨HadronAction.NucleonInventory.full_part_floor, by rw [proton_lines]⟩

/-! ## Occupied phase versus reservation

The following ceiling identities concern a supplied additional occupied phase `δ`.
They do not derive `δ` or count independently reserved encoding levels. The colour-state
encoding bounds in `PairSubRecord` neither saturate those levels nor establish disjoint
registers for overlapping baryon pairs. -/

/-- **A held state that fits the slack adds no line.** -/
theorem held_state_fits (m δ : ℝ) (n : ℕ) (hm : lines m = n) (hδ : 0 ≤ δ)
    (hfit : m + δ ≤ (n : ℝ) * (Real.pi * (E8Substrate.E8Values.Delta : ℝ))) :
    lines (m + δ) = n := by
  apply le_antisymm
  · unfold lines
    exact Nat.ceil_le.mpr (by rw [div_le_iff₀ line_pos]; exact hfit)
  · rw [← hm]
    unfold lines
    exact Nat.ceil_mono (by gcongr; linarith)

/-- **A held state past the slack adds exactly one line** (when it is at most one line). -/
theorem held_state_new_line (m δ : ℝ) (n : ℕ)
    (hover : (n : ℝ) * (Real.pi * (E8Substrate.E8Values.Delta : ℝ)) < m + δ)
    (hle : m + δ ≤ ((n : ℝ) + 1) * (Real.pi * (E8Substrate.E8Values.Delta : ℝ))) :
    lines (m + δ) = n + 1 := by
  unfold lines
  apply le_antisymm
  · exact Nat.ceil_le.mpr (by rw [div_le_iff₀ line_pos]; push_cast; exact hle)
  · exact Nat.lt_ceil.mpr (by rw [lt_div_iff₀ line_pos]; exact hover)

end HadronConstants.MesonLines
