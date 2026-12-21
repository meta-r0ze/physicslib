import HadronAction.InterfaceBilling
import HadronAction.PionExecution
import HadronAction.PionMaintenance
import HadronAction.MesonInventory
import HadronAction.KaonExecution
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
    (q : HadronAction.KaonExecution.KaonIndex → LightParams) (b : Q)
    (w : AdmittedExecution ℝ PersistenceMechanics.UnitaryPillars.UnitaryProtocol)
    (hb : PersistenceMechanics.PillarNecessity.ProtocolReading.Coherent b)
    (hq : ∀ i, lightEnergy (q i).ε (q i).m ≤ Real.pi * (E8Substrate.E8Values.Delta : ℝ)) :
    let c := linesComposite (n := 6) (HadronAction.KaonExecution.kaonQRow q) b w
      kaonPlusOverhead kaonPlusOverhead_nonneg Real.pi
    (∀ i, (c.part i).Persists) ∧
      PersistenceMechanics.PillarNecessity.ProtocolReading.Coherent c.binding ∧
      c.interface.overhead ≤ c.interface.capacity + c.slack ∧
      PersistenceMechanics.ImpedanceMatching.Admissible c.interface.incident c.interface.reserve
        c.interface.source c.interface.load := by
  have hq' : ∀ i : Fin 7,
      lightEnergy ((HadronAction.KaonExecution.kaonQRow q) i).ε
        ((HadronAction.KaonExecution.kaonQRow q) i).m ≤
          Real.pi * (E8Substrate.E8Values.Delta : ℝ) :=
    fun i => hq _
  exact lines_binding_holds (n := 6) (q := HadronAction.KaonExecution.kaonQRow q) b w _
    kaonPlusOverhead_nonneg Real.pi Real.pi le_rfl hb hq'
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

/-! ## The π⁰ refresh inventory and the π⁺ interface line -/

open E8Action.Execution.MovingRecord

/-- **The π⁰ refresh inventory matches the row.** With each part at the row budget `pion0Beta` per
tick and the binding overhead `pion0Overhead`, the total priced refresh work is
`CompositeMasses.pion0`; the interface account is empty and the parts' slack carries the binding
overhead. -/
theorem pion0_inventory_row (q : Fin 2 → LightParams)
    (hrow : ∀ i, lightEnergy (q i).ε (q i).m *
      E8Substrate.ClockScale.recordTick.electronUnits = pion0Beta) :
    let hτ := E8Substrate.ClockScale.recordTick.positive
    let B := HadronAction.MesonInventory.pion0Cycle q
      E8Substrate.ClockScale.recordTick.electronUnits hτ pion0Overhead pion0Overhead_nonneg
    B.accountOps (Sum.inr true) = ∅ ∧
      (∑ op, B.price op) = CompositeMasses.pion0 ∧
      pion0Overhead ≤ 2 * Real.pi - ∑ i, lightEnergy (q i).ε (q i).m *
        E8Substrate.ClockScale.recordTick.electronUnits := by
  intro hτ B
  have hsum : (∑ i : Fin 2, lightEnergy (q i).ε (q i).m *
      E8Substrate.ClockScale.recordTick.electronUnits) = 2 * pion0Beta := by
    simp_rw [hrow]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  refine ⟨HadronAction.MesonInventory.pion0Cycle_no_interface q _ hτ _ _, ?_, ?_⟩
  · rw [HadronAction.MesonInventory.pion0Cycle_total]
    simp_rw [HadronAction.PionExecution.pairParts_demand q _ hτ]
    rw [hsum, pion0_phase_partition]
    have hD : (E8Substrate.E8Values.Delta : ℝ) ≠ 0 := by
      rw [E8Substrate.E8Values.Delta_eq]; norm_num
    field_simp [hD]
  · rw [hsum]
    have hfit := pion0_fit
    have hcast : ((1 : ℕ) : ℝ) + 1 = 2 := by norm_num
    rw [hcast] at hfit
    norm_num at hfit ⊢
    linarith

/-- The π⁺ charged-return difference: the boundary difference between π⁺ and π⁰, i.e.
`9 - (σ - χ) α / χ` per refresh (`CompositeTemplate.pion_charged_returns`). -/
def pionPlusChargedTotal : ℝ :=
  HadronConstants.CompositeTemplate.boundary Composite.pionPlus
      (HadronConstants.CompositeTemplate.proposed Composite.pionPlus) -
    HadronConstants.CompositeTemplate.boundary Composite.pion0
      (HadronConstants.CompositeTemplate.proposed Composite.pion0)

theorem pionPlusChargedTotal_eq :
    pionPlusChargedTotal =
      9 - ((E8Substrate.E8Values.sigma : ℝ) - E8Substrate.E8Values.chi) /
        E8Substrate.E8Values.chi * E8Constants.Values.alpha :=
  HadronConstants.CompositeTemplate.pion_charged_returns

theorem pionPlusChargedTotal_gt_two_pi :
    2 * Real.pi < pionPlusChargedTotal := by
  rw [pionPlusChargedTotal_eq]
  have ha := E8Constants.Values.alpha_bounds
  have hα0 : 0 < E8Constants.Values.alpha := lt_trans (by norm_num) ha.1
  rw [E8Substrate.E8Values.sigma_eq, E8Substrate.E8Values.chi_eq]
  have hterm : ((5 : ℝ) - 2) / 2 * E8Constants.Values.alpha < 1 := by
    nlinarith [ha.1, ha.2]
  have hpi : 2 * Real.pi < 7 := by linarith [Real.pi_lt_d20]
  linarith

theorem pionPlusChargedTotal_lt_three_pi :
    pionPlusChargedTotal < 3 * Real.pi := by
  rw [pionPlusChargedTotal_eq]
  have ha := E8Constants.Values.alpha_bounds
  have hα0 : 0 < E8Constants.Values.alpha := lt_trans (by norm_num) ha.1
  rw [E8Substrate.E8Values.sigma_eq, E8Substrate.E8Values.chi_eq]
  have hnum : 9 - ((5 : ℝ) - 2) / 2 * E8Constants.Values.alpha ≤ 9 := by
    nlinarith [hα0, ha.2]
  have hpi : (9 : ℝ) < 3 * Real.pi := by linarith [Real.pi_gt_three]
  linarith

theorem pionPlusChargedTotal_nonneg : 0 ≤ pionPlusChargedTotal := by
  have h := pionPlusChargedTotal_gt_two_pi
  have hp := Real.pi_pos
  linarith

/-- The π⁺ interface line's per-tick price: the charged-return total over the refresh. -/
def pionPlusLinePrice : ℝ :=
  pionPlusChargedTotal / (E8Substrate.E8Values.Delta : ℝ)

theorem pionPlusLinePrice_total :
    (E8Substrate.E8Values.Delta : ℝ) * pionPlusLinePrice = pionPlusChargedTotal := by
  unfold pionPlusLinePrice
  have hD : (E8Substrate.E8Values.Delta : ℝ) ≠ 0 := by
    rw [E8Substrate.E8Values.Delta_eq]; norm_num
  field_simp [hD]

theorem pionPlusLinePrice_nonneg : 0 ≤ pionPlusLinePrice := by
  unfold pionPlusLinePrice
  exact div_nonneg pionPlusChargedTotal_nonneg (by
    rw [E8Substrate.E8Values.Delta_eq]; norm_num)

theorem pionPlusLinePrice_le_pi : pionPlusLinePrice ≤ Real.pi := by
  unfold pionPlusLinePrice
  rw [E8Substrate.E8Values.Delta_eq]
  have hle : pionPlusChargedTotal ≤ 3 * Real.pi := le_of_lt pionPlusChargedTotal_lt_three_pi
  have hdiv : pionPlusChargedTotal / 43 ≤ (3 * Real.pi) / 43 :=
    div_le_div_of_nonneg_right hle (by norm_num)
  have hpi : (3 * Real.pi) / 43 < Real.pi := by
    have h := Real.pi_pos
    nlinarith
  linarith

/-- **π⁺ with its interface line persists** when the line carries the charged-return line price
`pionPlusLinePrice` and the binding overhead is `pion0Overhead`. It has the same parts and binding
as π⁰ plus one interface line (`pionPlusInterface`, capacity `π`). -/
theorem pionPlus_persists_row (q : Fin 2 → LightParams)
    (hrow : ∀ i, lightEnergy (q i).ε (q i).m *
      E8Substrate.ClockScale.recordTick.electronUnits = pion0Beta)
    (d : ℝ) (hd : d ≠ 0) (θ : ℝ) (hθ : 0 < θ) (hπθ : θ ≤ Real.pi) :
    (HadronAction.MesonInventory.pionPlusExecution q
      E8Substrate.ClockScale.recordTick.electronUnits
      E8Substrate.ClockScale.recordTick.positive
      (pion0Overhead + pionPlusLinePrice)
      (add_nonneg pion0Overhead_nonneg pionPlusLinePrice_nonneg)
      d hd θ hθ).Persists := by
  apply HadronAction.MesonInventory.pionPlus_persists q _ _
    (pion0Overhead + pionPlusLinePrice)
    (add_nonneg pion0Overhead_nonneg pionPlusLinePrice_nonneg) d hd θ hθ hπθ
  · intro i
    rw [hrow i]
    exact pion0Beta_le
  · have hsum : (∑ i, lightEnergy (q i).ε (q i).m *
        E8Substrate.ClockScale.recordTick.electronUnits) = 2 * pion0Beta := by
      simp_rw [hrow]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    rw [hsum]
    have hfit := pion0_fit
    have hcast : ((1 : ℕ) : ℝ) + 1 = 2 := by norm_num
    rw [hcast] at hfit
    norm_num at hfit ⊢
    have hline := pionPlusLinePrice_le_pi
    linarith

/-- The π⁺ interface line's billed work per refresh is the charged-return difference
`9 - (σ - χ) α / χ`. -/
theorem pionPlus_interface_per_refresh :
    (∑ op, (HadronAction.MesonInventory.lineCycle pionPlusLinePrice
      pionPlusLinePrice_nonneg).price op) = pionPlusChargedTotal := by
  rw [HadronAction.MesonInventory.lineCycle_total]
  exact pionPlusLinePrice_total

theorem pionPlus_interface_per_refresh_eq :
    (∑ op, (HadronAction.MesonInventory.lineCycle pionPlusLinePrice
      pionPlusLinePrice_nonneg).price op) =
      9 - ((E8Substrate.E8Values.sigma : ℝ) - E8Substrate.E8Values.chi) /
        E8Substrate.E8Values.chi * E8Constants.Values.alpha := by
  rw [pionPlus_interface_per_refresh, pionPlusChargedTotal_eq]

theorem pionPlus_interface_workAt (t : Fin 43) :
    (HadronAction.MesonInventory.lineCycle pionPlusLinePrice
      pionPlusLinePrice_nonneg).workAt t = pionPlusLinePrice :=
  HadronAction.MesonInventory.lineCycle_workAt _ _ t

theorem pionPlus_interface_fits (t : Fin 43) :
    (HadronAction.MesonInventory.lineCycle pionPlusLinePrice
      pionPlusLinePrice_nonneg).workAt t ≤ Real.pi :=
  HadronAction.MesonInventory.lineCycle_fits _ _ pionPlusLinePrice_le_pi t

/-- The interface line's work preserves the pair's common clock. -/
theorem pionPlus_interface_preserves_clock
    (q : Fin 2 → LightParams) (τ : ℝ) (hτ : 0 < τ) (op : Fin 43 × Fin 1) :
    (PersistenceMechanics.Execution.CompositeExecution.classifiedCycle
      (HadronAction.MesonInventory.lineCycle pionPlusLinePrice pionPlusLinePrice_nonneg)
      HadronAction.PionExecution.pairClock
      (fun _ => HadronAction.PionExecution.pairAtTick q τ hτ 0)
      (fun _ => HadronAction.PionExecution.pairAtTick q τ hτ 0)).owner op = false :=
  HadronAction.MesonInventory.lineCycle_preserves_clock q τ hτ _ _ op

/-! ### The local update: nine colour returns on the interface line -/

/-- The nine colour-return events on one line, three per tick at ticks 0, 1, 2, fit the line's
`π`-per-tick bound. -/
theorem pionPlus_colour_return_fits (t : Fin 43) :
    (HadronAction.MesonInventory.colourReturnCycle pionPlusChargedTotal
      pionPlusChargedTotal_nonneg).workAt t ≤ Real.pi :=
  HadronAction.MesonInventory.colourReturnCycle_fits _ _
    (le_of_lt pionPlusChargedTotal_lt_three_pi) t

theorem pionPlus_colour_return_registered_card
    (r : HadronAction.MesonInventory.ColourState) :
    (PersistenceMechanics.TickRegistration.registered r
      (HadronAction.MesonInventory.colourRefreshWord r)).card = 8 :=
  HadronAction.MesonInventory.colourRefresh_registered_card r

theorem pionPlus_colour_return_word_card
    (r : HadronAction.MesonInventory.ColourState) :
    (HadronAction.MesonInventory.colourRefreshWord r).toFinset.card = 9 :=
  HadronAction.MesonInventory.colourRefreshWord_card r

theorem pionPlus_colour_return_three_ticks :
    3 ≤ (Finset.univ.image
      (HadronAction.MesonInventory.colourReturnCycle pionPlusChargedTotal
        pionPlusChargedTotal_nonneg).slot).card :=
  HadronAction.MesonInventory.colourReturnCycle_slots_at_least_three _ _
    pionPlusChargedTotal_gt_two_pi pionPlus_colour_return_fits


/-! ## Kaon parts, binding and the two kaon lines -/

/-- K⁺'s charged line work per refresh: the nine charged returns and the common loop load. -/
def kaonPlusChargedTotal : ℝ :=
  HadronConstants.CompositeTemplate.chargedReturns Composite.kaonPlus +
    (HadronConstants.CompositeTemplate.proposed Composite.kaonPlus).chargeLoad *
      E8Constants.Values.alpha

theorem kaonPlusChargedTotal_eq :
    kaonPlusChargedTotal =
      9 - ((E8Substrate.E8Values.sigma : ℝ) - E8Substrate.E8Values.chi) /
        E8Substrate.E8Values.chi * E8Constants.Values.alpha := by
  unfold kaonPlusChargedTotal
  simp only [HadronConstants.CompositeTemplate.chargedReturns_kaonPlus,
    HadronConstants.CompositeTemplate.proposed, HadronAction.HadronForm.kaonPlus_open,
    HadronAction.HadronForm.lineParts_kaonPlus,
    HadronAction.HadronForm.charged_switches.2.2.2.2.1, ↓reduceIte, Nat.one_ne_zero]
  ring

/-- K⁺'s charged line has the same per-refresh total as π⁺'s: `9 − (σ−χ)α/χ`. -/
theorem kaonPlusChargedTotal_eq_pionPlus :
    kaonPlusChargedTotal = pionPlusChargedTotal := by
  rw [kaonPlusChargedTotal_eq, pionPlusChargedTotal_eq]

/-- K⁺'s interface line per-tick price. -/
def kaonPlusLinePrice : ℝ :=
  kaonPlusChargedTotal / (E8Substrate.E8Values.Delta : ℝ)

/-- The π⁺ line price equals K⁺'s line price: both carry the charged returns and loop load. -/
theorem kaonPlusLinePrice_eq : kaonPlusLinePrice = pionPlusLinePrice := by
  unfold kaonPlusLinePrice pionPlusLinePrice
  rw [kaonPlusChargedTotal_eq_pionPlus]

theorem kaonPlusLinePrice_nonneg : 0 ≤ kaonPlusLinePrice := by
  rw [kaonPlusLinePrice_eq]; exact pionPlusLinePrice_nonneg

theorem kaonPlusLinePrice_le_pi : kaonPlusLinePrice ≤ Real.pi := by
  rw [kaonPlusLinePrice_eq]; exact pionPlusLinePrice_le_pi

theorem kaonPlusLinePrice_total :
    (E8Substrate.E8Values.Delta : ℝ) * kaonPlusLinePrice = kaonPlusChargedTotal := by
  unfold kaonPlusLinePrice
  have hD : (E8Substrate.E8Values.Delta : ℝ) ≠ 0 := by
    rw [E8Substrate.E8Values.Delta_eq]; norm_num
  field_simp [hD]

theorem kaonPlus_interface_workAt (t : Fin 43) :
    (HadronAction.KaonExecution.kaonInterfaceOps kaonPlusLinePrice
      kaonPlusLinePrice_nonneg).workAt t = kaonPlusLinePrice :=
  HadronAction.KaonExecution.kaonInterfaceOps_workAt _ _ t

theorem kaonPlus_interface_per_refresh :
    (∑ op, (HadronAction.KaonExecution.kaonInterfaceOps kaonPlusLinePrice
      kaonPlusLinePrice_nonneg).price op) = kaonPlusChargedTotal := by
  rw [← PersistenceMechanics.OperationalBilling.Cycle.workAt_total]
  simp only [kaonPlus_interface_workAt, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  exact kaonPlusLinePrice_total

theorem kaonPlus_interface_per_refresh_eq :
    (∑ op, (HadronAction.KaonExecution.kaonInterfaceOps kaonPlusLinePrice
      kaonPlusLinePrice_nonneg).price op) =
      9 - ((E8Substrate.E8Values.sigma : ℝ) - E8Substrate.E8Values.chi) /
        E8Substrate.E8Values.chi * E8Constants.Values.alpha := by
  rw [kaonPlus_interface_per_refresh, kaonPlusChargedTotal_eq]

theorem kaonPlus_interface_fits (t : Fin 43) :
    (HadronAction.KaonExecution.kaonInterfaceOps kaonPlusLinePrice
      kaonPlusLinePrice_nonneg).workAt t ≤ Real.pi := by
  rw [kaonPlus_interface_workAt]; exact kaonPlusLinePrice_le_pi

theorem kaonPlus_interface_preserves_clock
    (q : HadronAction.KaonExecution.KaonIndex → LightParams) (τ : ℝ) (hτ : 0 < τ)
    (op : Fin 43 × Fin 1) :
    (PersistenceMechanics.Execution.CompositeExecution.classifiedCycle
      (HadronAction.KaonExecution.kaonInterfaceOps kaonPlusLinePrice kaonPlusLinePrice_nonneg)
      HadronAction.PionExecution.lineClock
      (fun _ => HadronAction.PionExecution.lineAtTick
        (HadronAction.KaonExecution.kaonQ q) τ hτ 0)
      (fun _ => HadronAction.PionExecution.lineAtTick
        (HadronAction.KaonExecution.kaonQ q) τ hτ 0)).owner op = false :=
  HadronAction.KaonExecution.kaonInterfaceOps_preserves_clock q τ hτ _ _ op

/-- `K⁺`'s overhead over seven full part lines, per refresh. -/
theorem kaonPlusOverhead_refresh :
    (E8Substrate.E8Values.Delta : ℝ) * kaonPlusOverhead =
      CompositeMasses.kaonPlus - 7 * (Real.pi * (E8Substrate.E8Values.Delta : ℝ)) := by
  unfold kaonPlusOverhead
  have hD : (E8Substrate.E8Values.Delta : ℝ) ≠ 0 := by
    rw [E8Substrate.E8Values.Delta_eq]; norm_num
  field_simp [hD]

/-- **The K⁺ row is larger than the charged line alone.** `kaonPlusOverhead` per refresh is
`K⁺ − 7πΔ`; this is strictly above the nine charged returns less the loop load. The remaining
strange/content residual has to sit on the same interface line (or exceed seven part lines). -/
theorem kaonPlusChargedTotal_lt_kaonPlusOverhead_refresh :
    kaonPlusChargedTotal < (E8Substrate.E8Values.Delta : ℝ) * kaonPlusOverhead := by
  rw [kaonPlusChargedTotal_eq, kaonPlusOverhead_refresh, E8Substrate.E8Values.Delta_eq]
  have hM := CompositeMasses.kaonPlus_value
  have hp := Real.pi_lt_d2
  have ha := E8Constants.Values.alpha_bounds
  have hα0 : 0 < E8Constants.Values.alpha := lt_trans (by norm_num) ha.1
  rw [E8Substrate.E8Values.sigma_eq, E8Substrate.E8Values.chi_eq]
  have hH : 9 - ((5 : ℝ) - 2) / 2 * E8Constants.Values.alpha < 9 := by
    nlinarith [hα0, ha.2]
  have hprod : 7 * (Real.pi * (43 : ℝ)) < 7 * (3.15 * 43) := by
    nlinarith [hp]
  norm_num at hprod ⊢
  linarith [hM.1, hH, hprod]

/-- **A charged-only K⁺ line cannot carry the row.** If each of the seven part demands is at most
`π` and the interface carried only `kaonPlusChargedTotal/Δ`, the booked phase would be below the
row. -/
theorem kaonPlus_charged_line_only_insufficient
    (q : HadronAction.KaonExecution.KaonIndex → LightParams) (τ : ℝ) (_hτ : 0 < τ)
    (hq : ∀ i, lightEnergy (q i).ε (q i).m * τ ≤ Real.pi)
    (hrow : (E8Substrate.E8Values.Delta : ℝ) *
      ((∑ i : HadronAction.KaonExecution.KaonIndex,
        lightEnergy (q i).ε (q i).m * τ) + kaonPlusChargedTotal /
        (E8Substrate.E8Values.Delta : ℝ)) = CompositeMasses.kaonPlus) : False := by
  have hsum : (∑ i : HadronAction.KaonExecution.KaonIndex,
      lightEnergy (q i).ε (q i).m * τ) ≤ 7 * Real.pi := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hq i)
    calc (∑ i : HadronAction.KaonExecution.KaonIndex,
          lightEnergy (q i).ε (q i).m * τ)
        ≤ ∑ _i : HadronAction.KaonExecution.KaonIndex, Real.pi := h
      _ = (Fintype.card HadronAction.KaonExecution.KaonIndex : ℝ) * Real.pi := by simp
      _ = 7 * Real.pi := by rw [HadronAction.KaonExecution.kaonIndex_card_seven]; norm_num
  have hD : (E8Substrate.E8Values.Delta : ℝ) ≠ 0 := by
    rw [E8Substrate.E8Values.Delta_eq]; norm_num
  have hrow' : (E8Substrate.E8Values.Delta : ℝ) *
      (∑ i, lightEnergy (q i).ε (q i).m * τ) + kaonPlusChargedTotal =
      CompositeMasses.kaonPlus := by
    rw [mul_add, mul_div_cancel₀ _ hD] at hrow
    exact hrow
  have hsumD : (E8Substrate.E8Values.Delta : ℝ) *
      (∑ i, lightEnergy (q i).ε (q i).m * τ) ≤
      7 * (Real.pi * (E8Substrate.E8Values.Delta : ℝ)) := by
    have hΔ0 : 0 ≤ (E8Substrate.E8Values.Delta : ℝ) := by positivity
    have := mul_le_mul_of_nonneg_left hsum hΔ0
    nlinarith [this]
  have hcontr := kaonPlusChargedTotal_lt_kaonPlusOverhead_refresh
  rw [kaonPlusOverhead_refresh] at hcontr
  linarith

/-- K⁰'s overhead over seven full part lines, per tick. -/
def kaon0Overhead : ℝ :=
  (CompositeMasses.kaon0 - 7 * (Real.pi * (E8Substrate.E8Values.Delta : ℝ))) /
    (E8Substrate.E8Values.Delta : ℝ)

private theorem kaon0_coarse : (973 : ℝ) < CompositeMasses.kaon0 ∧
    CompositeMasses.kaon0 < 974 := by
  have hm : HadronConstants.CompositeMasses.me = (0.51099895069 : ℝ) := rfl
  have hk := CompositeMasses.kaon0_mev_value
  have h1 : (497.612411 : ℝ) < CompositeMasses.kaon0 * (0.51099895069 : ℝ) := by
    simpa [hm] using hk.1
  have h2 : CompositeMasses.kaon0 * (0.51099895069 : ℝ) < 497.612412 := by
    simpa [hm] using hk.2
  constructor <;> nlinarith

theorem kaon0Overhead_nonneg : 0 ≤ kaon0Overhead := by
  unfold kaon0Overhead
  rw [E8Substrate.E8Values.Delta_eq]
  have hk := kaon0_coarse
  have hp := Real.pi_lt_d2
  have hprod : 7 * (Real.pi * (43 : ℝ)) < 7 * (3.15 * 43) := by nlinarith [hp]
  norm_num at hprod ⊢
  exact div_nonneg (by linarith [hk.1, hprod]) (by norm_num)

theorem kaon0Overhead_le_pi : kaon0Overhead ≤ Real.pi := by
  unfold kaon0Overhead
  have hDpos : (0 : ℝ) < (E8Substrate.E8Values.Delta : ℝ) := by
    rw [E8Substrate.E8Values.Delta_eq]; norm_num
  rw [div_le_iff₀ hDpos]
  rw [E8Substrate.E8Values.Delta_eq]
  have hk := kaon0_coarse
  have hp := Real.pi_gt_d2
  have hprod : 8 * (Real.pi * (43 : ℝ)) > 8 * (3.14 * 43) := by nlinarith [hp]
  norm_num at hprod ⊢
  linarith [hk.2, hprod]

/-- **K⁺ with its derived binding persists** at the row overhead, seven line parts within `π`
and one interface line of capacity `π`. -/
theorem kaonPlus_persists_row (q : HadronAction.KaonExecution.KaonIndex → LightParams)
    (hq : ∀ i, lightEnergy (q i).ε (q i).m *
      E8Substrate.ClockScale.recordTick.electronUnits ≤ Real.pi)
    (d : ℝ) (hd : d ≠ 0) (θ : ℝ) (hθ : 0 < θ) (hπθ : θ ≤ Real.pi) :
    (HadronAction.KaonExecution.kaonPlusExecution q
      E8Substrate.ClockScale.recordTick.electronUnits
      E8Substrate.ClockScale.recordTick.positive
      kaonPlusOverhead kaonPlusOverhead_nonneg d hd θ hθ).Persists := by
  apply HadronAction.KaonExecution.kaonPlus_persists q _ _ _ _ d hd θ hθ hπθ hq
  have hsum : (∑ i : HadronAction.KaonExecution.KaonIndex,
      lightEnergy (q i).ε (q i).m *
      E8Substrate.ClockScale.recordTick.electronUnits) ≤ 7 * Real.pi := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hq i)
    calc (∑ i : HadronAction.KaonExecution.KaonIndex,
          lightEnergy (q i).ε (q i).m *
            E8Substrate.ClockScale.recordTick.electronUnits)
        ≤ ∑ _i : HadronAction.KaonExecution.KaonIndex, Real.pi := h
      _ = (Fintype.card HadronAction.KaonExecution.KaonIndex : ℝ) * Real.pi := by simp
      _ = 7 * Real.pi := by rw [HadronAction.KaonExecution.kaonIndex_card_seven]; norm_num
  linarith [kaonPlusOverhead_le]

/-- **K⁰ with its derived binding persists** at the neutral row overhead, seven line parts
within `π` and one neutral line of capacity `π`. -/
theorem kaon0_persists_row (q : HadronAction.KaonExecution.KaonIndex → LightParams)
    (hq : ∀ i, lightEnergy (q i).ε (q i).m *
      E8Substrate.ClockScale.recordTick.electronUnits ≤ Real.pi)
    (d : ℝ) (hd : d ≠ 0) (θ : ℝ) (hθ : 0 < θ) (hπθ : θ ≤ Real.pi) :
    (HadronAction.KaonExecution.kaon0Execution q
      E8Substrate.ClockScale.recordTick.electronUnits
      E8Substrate.ClockScale.recordTick.positive
      kaon0Overhead kaon0Overhead_nonneg d hd θ hθ).Persists := by
  apply HadronAction.KaonExecution.kaon0_persists q _ _ _ _ d hd θ hθ hπθ hq
  have hsum : (∑ i : HadronAction.KaonExecution.KaonIndex,
      lightEnergy (q i).ε (q i).m *
      E8Substrate.ClockScale.recordTick.electronUnits) ≤ 7 * Real.pi := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hq i)
    calc (∑ i : HadronAction.KaonExecution.KaonIndex,
          lightEnergy (q i).ε (q i).m *
            E8Substrate.ClockScale.recordTick.electronUnits)
        ≤ ∑ _i : HadronAction.KaonExecution.KaonIndex, Real.pi := h
      _ = (Fintype.card HadronAction.KaonExecution.KaonIndex : ℝ) * Real.pi := by simp
      _ = 7 * Real.pi := by rw [HadronAction.KaonExecution.kaonIndex_card_seven]; norm_num
  linarith [kaon0Overhead_le_pi]

/-- **The K⁺ row inventory** has seven line parts, the binding and one interface line; its
per-tick work is part demand plus binding overhead plus line price. The row itself is obtained at
the full seven lines with `kaonPlusOverhead` and the charged line at `kaonPlusLinePrice` only if
the rest of the content/strange residual is booked somewhere — the charged line alone is
insufficient (`kaonPlus_charged_line_only_insufficient`). -/
theorem kaonPlus_inventory_workAt
    (q : HadronAction.KaonExecution.KaonIndex → LightParams) (τ : ℝ) (_hτ : 0 < τ)
    (ov : ℝ) (hov : 0 ≤ ov) (linePrice : ℝ) (hline : 0 ≤ linePrice) (t : Fin 43) :
    (HadronAction.KaonExecution.kaonCycle q τ _hτ ov hov linePrice hline).workAt t =
      (∑ i : HadronAction.KaonExecution.KaonIndex,
        (HadronAction.KaonExecution.kaonLine q τ _hτ i).model.demand) + ov + linePrice :=
  HadronAction.KaonExecution.kaonCycle_workAt q τ _hτ ov hov linePrice hline t


open E8Action.Execution PersistenceMechanics.Execution E8Action.Execution.MovingRecord in
/-- **`K⁺` as a seven-line composite with its derived binding:** the strange-exchange binding
`strangeExchangeBinding` is coherent, so the row no longer takes a supplied binding. -/
theorem kaonPlus_binding_holds_derived
    (q : HadronAction.KaonExecution.KaonIndex → LightParams)
    (w : AdmittedExecution ℝ PersistenceMechanics.UnitaryPillars.UnitaryProtocol)
    (hq : ∀ i, lightEnergy (q i).ε (q i).m ≤ Real.pi * (E8Substrate.E8Values.Delta : ℝ)) :
    let c := linesComposite (n := 6) (HadronAction.KaonExecution.kaonQRow q)
      HadronAction.KaonExecution.strangeExchangeBinding w
      kaonPlusOverhead kaonPlusOverhead_nonneg Real.pi
    (∀ i, (c.part i).Persists) ∧
      PersistenceMechanics.PillarNecessity.ProtocolReading.Coherent c.binding ∧
      c.interface.overhead ≤ c.interface.capacity + c.slack ∧
      PersistenceMechanics.ImpedanceMatching.Admissible c.interface.incident c.interface.reserve
        c.interface.source c.interface.load :=
  kaonPlus_binding_holds q _ w HadronAction.KaonExecution.strangeExchangeBinding_coherent hq

open E8Action.Execution PersistenceMechanics.Execution E8Action.Execution.MovingRecord in
/-- **`K⁰` as a seven-line composite with its derived binding**, one neutral line of capacity
`π`. -/
theorem kaon0_binding_holds_derived
    (q : HadronAction.KaonExecution.KaonIndex → LightParams)
    (w : AdmittedExecution ℝ PersistenceMechanics.UnitaryPillars.UnitaryProtocol)
    (hq : ∀ i, lightEnergy (q i).ε (q i).m ≤ Real.pi * (E8Substrate.E8Values.Delta : ℝ)) :
    let c := linesComposite (n := 6) (HadronAction.KaonExecution.kaonQRow q)
      HadronAction.KaonExecution.strangeExchangeBinding w
      kaon0Overhead kaon0Overhead_nonneg Real.pi
    (∀ i, (c.part i).Persists) ∧
      PersistenceMechanics.PillarNecessity.ProtocolReading.Coherent c.binding ∧
      c.interface.overhead ≤ c.interface.capacity + c.slack ∧
      PersistenceMechanics.ImpedanceMatching.Admissible c.interface.incident c.interface.reserve
        c.interface.source c.interface.load := by
  have hq' : ∀ i : Fin 7,
      lightEnergy ((HadronAction.KaonExecution.kaonQRow q) i).ε
        ((HadronAction.KaonExecution.kaonQRow q) i).m ≤
          Real.pi * (E8Substrate.E8Values.Delta : ℝ) :=
    fun i => hq _
  exact lines_binding_holds (n := 6) (q := HadronAction.KaonExecution.kaonQRow q) _
    w _ kaon0Overhead_nonneg Real.pi Real.pi le_rfl
    HadronAction.KaonExecution.strangeExchangeBinding_coherent hq'
    (by rw [sub_self, mul_zero, add_zero]; exact kaon0Overhead_le_pi)

/-- Calibration of the direct endpoint lift in PionExecution.binding_mode.
One refresh lasts one electron time unit. Even after supplying the part
budgets from pion0_inventory_row, the binding eigenphase cannot discharge
the remaining upkeep. The flip coefficient enters under a square root.
This excludes identifying those prices, without changing the row. -/
theorem pion0_link_shortfall :
    let E := lightEnergy 1 ChannelShares.unitShare
    let Δ := (E8Substrate.E8Values.Delta : ℝ)
    1 < E ∧ E < 1.003 ∧
    E < Δ * pion0Overhead ∧
    Δ * (2 * pion0Beta + E / Δ) < CompositeMasses.pion0 := by
  intro E Δ
  have he : E ^ 2 = 1 + (1/14 : ℝ)^2 := by
    unfold E
    rw [lightEnergy_sq,ChannelShares.unitShare,ChannelShares.quarkChannels]
    norm_num
  have hn : 0 ≤ E := Real.sqrt_nonneg _
  have hl : 1 < E := by nlinarith
  have hu : E < 1.003 := by nlinarith
  refine ⟨hl,hu,?_,?_⟩ <;> unfold Δ <;>
    simp only [pion0Overhead,pion0Beta,delta_real] <;> linarith [upkeep_bounds.1]

/-- The inventory hypothesis forces equal energy on the common tick.
Even allowing different light parameters, the occupied port vectors
therefore cannot already encode the binding mode wall by wall. -/
theorem pion0_inventory_embedding_excluded (q : Fin 2 → LightParams)
    (hrow : ∀ i, lightEnergy (q i).ε (q i).m *
      E8Substrate.ClockScale.recordTick.electronUnits = pion0Beta) :
    ¬ ∀ j : Fin 2, ∃ z : ℂ,
      ![lightMode (q 0).ε (q 0).m j, lightMode (q 1).ε (q 1).m j] =
        z • HadronAction.PionExecution.openPairBinding.v :=
  HadronAction.PionExecution.occupied_obstruction _ _
    (mul_right_cancel₀ E8Substrate.ClockScale.recordTick.positive.ne'
      ((hrow 0).trans (hrow 1).symm))

open HadronAction.MesonInventory HadronAction.PionExecution in
/-- If each non-refresh colour registration were separately charged
one electron unit, the word would already exceed both cells' upkeep.
The charged row counts valid electric comparisons, including the
refresh landing. Shared colour keys alone give no second invoice. -/
theorem pion0_colour_overrun (order : Fin 9 ≃ ColourState) :
    (E8Substrate.E8Values.Delta : ℝ) * pion0Overhead <
      ((PersistenceMechanics.TickRegistration.registered
        (colourTour order 0) (tourWord order)).card : ℝ) := by
  rw [(link_landings order).2, pion0Overhead, delta_real]
  norm_num
  linarith [upkeep_bounds.2]

end HadronConstants.MesonLines
