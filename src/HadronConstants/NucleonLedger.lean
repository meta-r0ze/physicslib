import HadronAction.ClosedHold
import HadronSubstrate.SingletReference
import HadronAction.NucleonInterface
import E8Substrate.PillarValues
import ParticleConstants.LightPair
import E8Action.PairSubRecord
import HadronSubstrate.Units
import HadronConstants.NucleonBase
import HadronConstants.HadronTemplate

/-!
# The nucleon ledger by the three nested systems

A nucleon is a `PersistenceMechanics.Execution.CompositeExecution` (`NucleonInterface.nucleon`): parts, an
interface under Paper III's three nested rules, and the whole's own record. This module writes the
nucleon ledger as one term per system row and proves the sum is `CompositeMasses.proton` and `neutron`.

Subsystems as in ParticleConstants `RowTemplate` (A Capacity, B record, C interface; review
2026-12-18: the reference, covering and binding were listed under Encoding and Capacity before,
but the particle rows book the reference credit, the holonomy, Toll legs and Margin in C):

| Subsystem | Term | Pillar | Source |
| --- | --- | --- | --- |
| A. Capacity Partitioning | `hold = Δ²` | Capacity | `hold_eq_held` (`ClosedHold.closed_hold_card`); 3 part lines + 11 binding lines (`MesonLines.nucleon_binding_lines`) |
| B. Reversible Encoding | colour and spin record | Map | no term yet (`SpinFlip` prices the spin pattern relative to the nucleon) |
| C. Impedance Matching | `reference = −1/D` | Rule-1 credit | `reference_eq_share` (`SingletReference`) |
| C. Impedance Matching | `covering = −πD` | Protocol | `covering_eq_pair` (FC `LightPair.pairCovering`) |
| C. Impedance Matching | `binding`: Toll legs and Margin | Toll, Margin | named; coefficients selected by data (`CompositeMassPulls`) |
| C. Impedance Matching | `boundary`: proton `−α(D + 1/D)`, neutron `σ/2` | charge load, content | named (HadronConstants TODO §1) |

`ledger_proton`, `ledger_neutron`: the four parts sum to the certified ledgers.
`neutron_minus_proton_systems`: n − p lives only in the boundary and binding rows; the hold, the
reference and the covering cancel.

The nucleon's covering is included in its `ud` pair and saved in the composite
that owns the sphere. This is the binding Protocol's saving (PersistenceMechanics
OVERVIEW, "The binding Protocol"). `pairEntry` includes `pairCovering` once.
`wholeEntry` saves it once. `nucleon_split` proves this is `SplitPricing`.
`nucleon_split_booking` gives both net entries and the merged booking.
The dynamical parts `dPair` and `dWhole` are nonnegative inputs. They are not
fixed here. These entries do not change the nucleon mass ledger.

This ledger has no separately labelled whole term. That bookkeeping does not prove the whole
has zero demand: `CompositeExecution.whole` is an independent supplied admitted execution.
`HandoffUpdate.closed` is a split-weight identity, not the missing six-pillar instance.

The boundary row read as content and electromagnetism (a reading under test, HadronConstants TODO §3):
the neutron's `σ/2` is `D − (σ − χ)/χ` at the E8 values (`neutron_boundary_split`), one more `d`
(`dContent`, `2.044` MeV) less the proton's leading self-energy (`protonSelfEnergyCount`, `0.766`
MeV). The charged pion's self-energy count is `σ + D = 9` (`pionSelfEnergyCount_eq`, `4.599` MeV;
lattice `4.60(20)`).
-/

noncomputable section
open HadronSubstrate HadronAction
namespace HadronConstants.NucleonLedger
open E8Substrate.E8Values
open HadronSubstrate.Units

open CompositeTemplate HadronForm Composite

/-- The binding row's overhead per tick. Like the muon's overhead
(`ParticleConstants.RowRecord.muonBinding_eq`), it consists of Toll and Margin terms.
It is positive and below `1/100` per tick (`nucleonBinding_pos`, `nucleonBinding_lt`).
It is far below one line per tick. These terms do not supply the binding's eleven
lines (`MesonLines.nucleon_binding_lines`); those lines carry the cone's phase. -/
def nucleonBinding (n : Nucleon) : ℝ := binding (proposed n.toComposite) / (Delta : ℝ)

theorem nucleonBinding_pos (n : Nucleon) : 0 < nucleonBinding n := by
  cases n <;> norm_num [nucleonBinding, binding, margin, proposed, Nucleon.toComposite, proton_closes,
    neutron_closes, charged_switches.1, charged_switches.2.1, E8Substrate.tollTerm_val,
    E8Substrate.marginTerm_val, sigma_eq, chi_eq, Delta_eq]

/-- The overhead is below one hundredth per tick for either nucleon. -/
theorem nucleonBinding_lt (n : Nucleon) : nucleonBinding n < 1 / 100 := by
  cases n <;> norm_num [nucleonBinding, binding, margin, proposed, Nucleon.toComposite, proton_closes,
    neutron_closes, charged_switches.1, charged_switches.2.1, E8Substrate.tollTerm_val,
    E8Substrate.marginTerm_val, sigma_eq, chi_eq, Delta_eq]

theorem hold_eq_held {x : Composite} (hc : Closes x) (hl : lineParts x = 0)
    (shape : E8Substrate.PersistenceCounts.CausalCones.Shape) :
    hold x = ((ParticleConstants.Localization.held shape 2).card : ℝ) := by
  simp only [hold, hc, ↓reduceIte, lineCost_of_zero hl, add_zero]
  rw [ClosedHold.closed_hold_card shape]

theorem reference_eq_share {x : Composite} (hc : Closes x) (r : E8Constants.General.ReferenceCapacity.Grid) (f : Fin D → ℝ)
    (hsym : ∀ σ : Equiv.Perm (Fin D), ∀ i, f (σ i) = f i)
    (htot : ∑ i, f i = (ParticleConstants.Localization.unitEventCost).value
      ((Finset.univ : Finset (Fin D)).biUnion fun _ => {r}))
    (i : Fin D) : reference x = -f i := by
  simp only [reference, hc, ↓reduceIte]
  exact ((HadronSubstrate.SingletReference.singlet_reference_share r f hsym htot i).2).symm

/-- A closed row saves exactly the pair covering. -/
theorem covering_eq_pair {x : Composite} (hc : Closes x) :
    covering x = -ParticleConstants.LightPair.pairCovering := by
  simp only [covering, hc, ↓reduceIte, HadronForm.base_residual_pair_covering]

/-- The `ud` pair's entry includes the structural covering and has no saving. -/
def pairEntry (dPair : ℝ) (hdPair : 0 ≤ dPair) : PersistenceMechanics.LedgerSigns.Entry where
  provision := dPair + ParticleConstants.LightPair.pairCovering
  saving := 0
  provision_nonneg := add_nonneg hdPair (by
    rw [ParticleConstants.LightPair.pairCovering_eq]
    positivity)
  saving_nonneg := le_rfl

/-- The owning composite's entry saves the pair's structural covering. -/
def wholeEntry (dWhole : ℝ) (hdWhole : 0 ≤ dWhole) : PersistenceMechanics.LedgerSigns.Entry where
  provision := dWhole
  saving := ParticleConstants.LightPair.pairCovering
  provision_nonneg := hdWhole
  saving_nonneg := by
    rw [ParticleConstants.LightPair.pairCovering_eq]
    positivity

/-- The nucleon entries obey the existing split-pricing contract. -/
theorem nucleon_split (dPair dWhole : ℝ) (hdPair : 0 ≤ dPair) (hdWhole : 0 ≤ dWhole) :
    ParticleConstants.CorrectionsII.SplitPricing dPair dWhole
      ParticleConstants.LightPair.pairCovering (pairEntry dPair hdPair) (wholeEntry dWhole hdWhole) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The negative covering term in the nucleon ledger is the whole's saving. -/
theorem covering_is_whole_saving {x : Composite} (hc : Closes x) (dWhole : ℝ) (hdWhole : 0 ≤ dWhole) :
    covering x = -(wholeEntry dWhole hdWhole).saving :=
  covering_eq_pair hc

/-- The pair carries the covering and the whole saves it. Their merged entry
includes it once and saves it once. Only the two dynamical parts remain net. -/
theorem nucleon_split_booking (dPair dWhole : ℝ) (hdPair : 0 ≤ dPair) (hdWhole : 0 ≤ dWhole) :
    (pairEntry dPair hdPair).net = dPair + ParticleConstants.LightPair.pairCovering ∧
    (wholeEntry dWhole hdWhole).net = dWhole - ParticleConstants.LightPair.pairCovering ∧
    ParticleConstants.CorrectionsII.DynamicalPricing (dPair + dWhole)
      ParticleConstants.LightPair.pairCovering
      (ParticleConstants.CorrectionsII.mergeEntries (pairEntry dPair hdPair) (wholeEntry dWhole hdWhole)) := by
  have h := nucleon_split dPair dWhole hdPair hdWhole
  exact ⟨(ParticleConstants.CorrectionsII.split_nets h).1,
    (ParticleConstants.CorrectionsII.split_nets h).2,
    ParticleConstants.CorrectionsII.split_merges h⟩

theorem ledger_proton : row proton = CompositeMasses.proton := rfl
theorem ledger_neutron : row neutron = CompositeMasses.neutron := rfl

/-- The hold, covering and reference cancel. -/
theorem neutron_minus_proton_systems :
    row neutron - row proton =
      (boundary neutron (proposed neutron) - boundary proton (proposed proton)) +
      (binding (proposed neutron) - binding (proposed proton)) := by
  rw [ledger_neutron, ledger_proton, HadronTemplate.neutron_minus_proton]
  simp only [rest, reference, neutron_closes, proton_closes, ↓reduceIte]
  ring

/-! ## The boundary row as content and electromagnetism (reading under test)

HadronConstants TODO §3, "Lead: the boundary row is electromagnetism plus content". Compared with lattice
QCD+QED, not derived: n − p is one more `d` (content) less the proton's electromagnetic
self-energy; π⁺ − π⁰ is almost all electromagnetic. -/

/-- Content: one more `d` carrier, `D` electron masses (`2.044` MeV). -/
def dContent : ℝ := (D : ℝ)

/-- The proton's leading electromagnetic self-energy count, `(σ − χ)/χ` electron masses
(`0.766` MeV). -/
def protonSelfEnergyCount : ℝ := ((sigma : ℝ) - (chi : ℝ)) / (chi : ℝ)

/-- The charged pion's electromagnetic self-energy count, `σ + D` electron masses (`4.599` MeV). -/
def pionSelfEnergyCount : ℝ := (sigma : ℝ) + (D : ℝ)

theorem neutron_boundary_split :
    boundary neutron (proposed neutron) = dContent - protonSelfEnergyCount := by
  simp [boundary, proposed, neutron_closes,
    charged_switches.2.1, dContent, protonSelfEnergyCount, sigma_eq, D_eq, chi_eq]
  norm_num

theorem boundary_split :
    boundary neutron (proposed neutron) - boundary proton (proposed proton) =
      dContent - (protonSelfEnergyCount -
        E8Constants.Values.alpha * ((D : ℝ) + 1 / (D : ℝ))) := by
  simp [boundary, proposed, proton_closes, neutron_closes, charged_switches.1,
    charged_switches.2.1, dContent, protonSelfEnergyCount, sigma_eq, D_eq, chi_eq]
  ring

theorem pionSelfEnergyCount_eq : pionSelfEnergyCount = 9 := by
  simp only [pionSelfEnergyCount]
  rw [sigma_eq, D_eq]
  norm_num


/-! ## The proposed Δ spin increment

The proposed occupation account assigns `9/2` lines to the nucleon and 9 to the Δ.
A common nine-level reservation and disjoint pair allocations are additional readings
(`PersistenceMechanics.CapacityPartitioning.occupied_le_reserved`). Δ⁺ reads the proton's boundary
row, Δ⁰ the neutron's. Δ⁺⁺ and Δ⁻ need charge 2 and −1 boundaries: open (§1 boundary coefficient).
Comparison (outside Lean): about `1249` MeV against `1232` (Breit–Wigner); the residual is item 1(d).
-/

/-- Proposed held-spin occupation for three spin-½ parts, using the canonical projector sum.
This prices the sum; it does not construct independent pair records. -/
def spinOccupation (twoS : ℕ) : ℝ :=
  3 * (E8Action.PairSpin.alignedPairs twoS 3 : ℝ) * line

/-- The proposed nucleon spin occupation evaluates to `9/2` lines. -/
theorem nucleon_spin_occupation :
    spinOccupation 1 = (9 / 2 : ℝ) * (Real.pi * (Delta : ℝ)) := by
  unfold spinOccupation line
  rw [E8Action.PairSpin.nucleon_aligned]
  norm_num

/-- The proposed Delta spin occupation evaluates to 9 lines. -/
theorem delta_spin_occupation :
    spinOccupation 3 = (9 : ℝ) * (Real.pi * (Delta : ℝ)) := by
  unfold spinOccupation line
  rw [E8Action.PairSpin.delta_aligned]
  norm_num

/-- The Δ ledger: the nucleon ledger with the spin occupation raised from `9/2` to `9` lines. -/
def deltaLedger (n : Nucleon) : ℝ := row n.toComposite + (spinOccupation 3 - spinOccupation 1)

theorem deltaLedger_eq (n : Nucleon) :
    deltaLedger n = row n.toComposite + (9 / 2 : ℝ) * (Real.pi * (Delta : ℝ)) := by
  unfold deltaLedger
  rw [delta_spin_occupation, nucleon_spin_occupation]
  ring

/-- Δ⁺ uses the proton's boundary row. -/
theorem deltaLedger_proton :
    deltaLedger .proton = CompositeMasses.proton + (9 / 2 : ℝ) * (Real.pi * (Delta : ℝ)) := by
  rw [deltaLedger_eq, Nucleon.toComposite, ledger_proton]

/-- **Δ⁺ in electron masses**, to four significant figures: about `2444`. -/
theorem deltaLedger_bounds :
    (2444 : ℝ) < deltaLedger .proton ∧ deltaLedger .proton < (2445 : ℝ) := by
  have hp := CompositeMasses.proton_value
  have hpi1 := Real.pi_gt_d20
  have hpi2 := Real.pi_lt_d20
  rw [deltaLedger_proton]
  constructor <;> nlinarith

end HadronConstants.NucleonLedger
