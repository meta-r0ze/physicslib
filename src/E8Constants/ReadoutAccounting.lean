import E8Constants.GaugeReadoutWeights
import E8Constants.GaugeTraceNormalization
import E8Constants.GaugeLedgers
import E8Constants.EventStiffness
import E8Constants.Partition
import E8Constants.General.ReferenceCapacity
import E8Constants.AvailabilityAudit
import E8Constants.SelectedAvailability
import E8Action.Machine.RefreshSchedule
import E8Substrate.Channels
import E8Substrate.DefectDescription
import E8Substrate.Distinctions
import E8Substrate.Lattices
import E8Substrate.NetCost
import PersistenceMechanics.LawSelection
import PersistenceMechanics.Service
import PersistenceMechanics.WorkSelection
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic

/-!
# Raw and effective gauge ledgers

`GaugeTraceNormalization` left an open choice. Under a uniform packet readout the trace
indices are weak `2`, colour `2`, hypercharge `10/3`. If the ledgers `43` and `129 + 5 + 16η`
are **raw** refresh weights, the indices multiply them and the weak fraction is
`s_raw = 5547/37777` (`raw_mixing_exact`). If they are **effective**, already index-weighted
stiffness, the fraction is the manuscript's `1849/8295` (`effective_work_matching`).
If raw floors and the greatest throughput decide, the raw reading wins (git: `a65eaf06`,
`GaugePersistenceChoice`), and queue persistence alone does not decide.

Preparation alone leaves this choice open.

* **The preparation is the selected law.** The framework's Selection Principle
  (`PersistenceMechanics.LawSelection`) keeps the uniform law among candidate preparations of the 16
  packet carriers. Each carrier then has weight `1/16` (`selected_is_uniform`), and its
  response indices are `2/16, 2/16, (10/3)/16` (`selected_indices`): exactly the uniform
  readout behind both readings. A nonuniform preparation that rescues the raw reading
  (`(6,3,6,3,2,2)/73`) is not the selected law.


With stiffness read on a common colour-invariant reference,
`ReferenceCharge.shared_colourless_reference_iff` and `lepton_reference_mixing`
give equal response indices. The event-priced route also yields the effective fraction
(`RootRepairRule.repairs_least`, `rule_chain_mixing`). A common unweighted
repair length misses the separate weak and colour repairs on Q.

The selection premises are those of `PersistenceMechanics.HazardForm`.

`ReferenceCharge` gives the reason: stiffness is read on a reference carrier, not through the
uniformly sampled packet, and the lepton-doublet reference has equal weak and hypercharge
indices, which is the effective reading.
-/

noncomputable section
namespace E8Constants.ReadoutAccounting
open E8Constants GaugeReadoutWeights

/-- Per-carrier weights of the selected preparation. -/
def selectedWeights : RequirementTable.Ty → ℝ := fun _ => 1 / 16

theorem channels_card : Fintype.card PacketGaugeActions.Channels = 16 := by decide

/-- **The selected preparation is uniform on the 16 carriers.** -/
theorem selected_is_uniform (c : PacketGaugeActions.Channels) :
    (PersistenceMechanics.LawSelection.uniform : PacketGaugeActions.Channels → ℝ) c =
      selectedWeights (channelType c) := by
  simp [PersistenceMechanics.LawSelection.uniform, selectedWeights]

/-- Its response indices are the uniform packet indices `2, 2, 10/3`, up to the common `1/16`. -/
theorem selected_indices :
    weakIndex selectedWeights = 2 / 16 ∧ colourIndex selectedWeights = 2 / 16 ∧
      hyperIndex selectedWeights = (10 / 3) / 16 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [weakIndex, colourIndex, hyperIndex, selectedWeights]

/-- W mass under the raw reading. -/
def rawWMass (mZ : ℝ) : ℝ := mZ * Real.sqrt (1 - 5547 / 37777)

end E8Constants.ReadoutAccounting
