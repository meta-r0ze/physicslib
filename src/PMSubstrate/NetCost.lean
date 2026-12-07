import PersistenceMechanics.LedgerSigns
import PersistenceMechanics.EventCount
import PMSubstrate.PersistenceEvents

/-!
# The vacuum ledger

The event arithmetic (`prob`, `expected_count_linear`, `removal_subtracts`,
`survival_factorizes`) is substrate-free and lives in `PersistenceMechanics.EventCount`.
This module keeps the VACUUM instance of `PersistenceMechanics.LedgerSigns`: its named
baseline is the uncoordinated transition set. It is not a universal pillar-name sign table.
Coordination itself may incur positive expenditures; only savings relative to that baseline
subtract.
-/

noncomputable section
namespace PMSubstrate.NetCost
open PersistenceMechanics.EventCount

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- The vacuum comparison names its uncoordinated event set as baseline.
The subset premise in vacuum_ledger_value prevents an overdrawn saving. -/
def vacuumLedger (removed baselineEvents : Finset Ω) :
    PersistenceMechanics.LedgerSigns.Ledger Unit where
 baselineName := "uncoordinated vacuum transitions"
 baseline := prob baselineEvents
 baseline_nonneg := prob_nonneg baselineEvents
 entry := fun _ => ⟨0, prob removed, le_rfl, prob_nonneg removed⟩

/-- Existing event-removal arithmetic is the baseline-relative ledger instance. -/
theorem vacuum_ledger_value (removed baselineEvents : Finset Ω) (h : removed⊆baselineEvents) :
    (vacuumLedger removed baselineEvents).value=prob (baselineEvents \ removed) := by
 simp [PersistenceMechanics.LedgerSigns.Ledger.value, vacuumLedger, removal_subtracts removed baselineEvents h]

end PMSubstrate.NetCost
