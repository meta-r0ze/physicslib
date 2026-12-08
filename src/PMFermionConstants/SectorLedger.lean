import PMFermionConstants.SectorMassReadings
/-!
# The A/B/C six-pillar ledger

`Subsystem` (A, B, C) and `Pillar` (the six pillars). `EventSource`, `SourcedEntry`: an entry with
its event source. `SectorLedger`: all eighteen entries, Capacity booked once.
-/
noncomputable section
namespace PMFermionConstants.SectorCurrency
open PMElementaryParticles
open PersistenceMechanics

/-- Each route has a named currency source; native means ALREADY priced in
events under a physical price/clock admission, not a dimensionless catch-all. -/
inductive EventSource where
 | native (q : Quantity .events)
 | phaseTick (q : Quantity .phaseTick)
 | phaseRefresh (q : Quantity .phaseRefresh)
 | cells (q : Quantity .cell)
 | payload (P : Quantity .events) (f : Quantity .payload) (positive : 0<f.amount) (bounded : f.amount≤1)
 | reflection (P : Quantity .events) (a : Quantity .reflection) (legs : ℕ) (nonneg : 0≤a.amount) (bounded : a.amount<1)
 | coupling (t : Quantity .coupling) (B : Quantity .events)
 | retained (weight : ℝ) (nonneg : 0≤weight) (bounded : weight≤1) (source : EventSource)

def EventSource.events : EventSource → Quantity .events
 | .native q => q
 | .phaseTick q => tickPhase q
 | .phaseRefresh q => refreshPhase q
 | .cells q => heldCells q
 | .payload P f _ _ => payloadCost P f
 | .reflection P a legs _ _ => reflectedCost P a legs
 | .coupling t B => couplingMass t B
 | .retained w _ _ source => ⟨w*source.events.amount⟩

structure SourcedEntry where
 provision : EventSource
 saving : EventSource
 provision_nonneg : 0≤provision.events.amount
 saving_nonneg : 0≤saving.events.amount

def SourcedEntry.events (entry : SourcedEntry) : Entry .events :=
 ⟨entry.provision.events,entry.saving.events,entry.provision_nonneg,entry.saving_nonneg⟩

def Entry.raw (entry : Entry .events) : LedgerSigns.Entry :=
 ⟨entry.provision.amount,entry.saving.amount,entry.provision_nonneg,entry.saving_nonneg⟩

inductive Subsystem | A | B | C deriving DecidableEq
inductive Pillar | capacity | map | margin | protocol | toll | governor deriving DecidableEq

instance : Fintype Subsystem := ⟨{.A,.B,.C}, by intro x; cases x <;> simp⟩
instance : Fintype Pillar := ⟨{.capacity,.map,.margin,.protocol,.toll,.governor}, by intro x; cases x <;> simp⟩

/-- All eighteen entries must be supplied, including unresolved ones. Missing
mechanisms are not inferred to have a zero bill. Capacity is booked once. -/
structure SectorLedger (base : LedgerSigns.Ledger Unit) where
 entry : Subsystem → Pillar → SourcedEntry
 capacity_once : ((entry .A .capacity).events).raw=base.entry ()
 savings_funded : (∑ i : Subsystem × Pillar,(entry i.1 i.2).saving.events.amount)≤
   base.baseline+∑ i : Subsystem × Pillar,(entry i.1 i.2).provision.events.amount

def SectorLedger.ledger {base : LedgerSigns.Ledger Unit} (sector : SectorLedger base) :
 LedgerSigns.Ledger (Subsystem × Pillar) where
 baselineName := base.baselineName
 baseline := base.baseline
 baseline_nonneg := base.baseline_nonneg
 entry := fun i => ((sector.entry i.1 i.2).events).raw

end PMFermionConstants.SectorCurrency
