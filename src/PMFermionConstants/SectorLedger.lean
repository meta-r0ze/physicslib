import PMFermionConstants.SectorMassReadings

/-!
# Assembly-ready event ledger (not a physical execution claim)

A/B/C each have six slots. Every provision and saving has an explicit event
source: phase, held cell, payload service, reflected event load, link readout,
or an ALREADY event-priced native execution. No dimensionless raw entry is
accepted. The latter case names a pricing admission; it proves no microscopic
rate. Retention multiplies an event source as a weight, not a cutoff.

The exact baseline is inherited from capacityLedger, and its Capacity entry
is included once. Physical ownership, clock, held-cone admission, record W/R,
colour isolation and interface/conjugate execution are still open. The audit
theorem lists these admissions rather than silently filling absent pillars
with zero. Generic A depth and C amplitude Governor bounds are proved; neither
is a proof of B colour isolation or of full physical persistence.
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

theorem ledger_nonnegative {base : LedgerSigns.Ledger Unit} (sector : SectorLedger base) :
 0≤sector.ledger.value := LedgerSigns.primitive_total_nonneg sector.ledger sector.savings_funded

theorem assembly_total {base : LedgerSigns.Ledger Unit} (sector : SectorLedger base) :
 sector.ledger.value=base.baseline+eventSum (fun i : Subsystem × Pillar => (sector.entry i.1 i.2).events) := by
 simp only [SectorLedger.ledger,LedgerSigns.Ledger.value,eventSum,Entry.raw,Entry.net]
 rw [Finset.sum_sub_distrib]
 ring

/-- A owns the original baseline. B and C have marginal entries only. -/
def SectorLedger.subsystemTotal {base : LedgerSigns.Ledger Unit}
 (sector : SectorLedger base) (subsystem : Subsystem) : ℝ :=
 (if subsystem=.A then base.baseline else 0)+eventSum (fun p => (sector.entry subsystem p).events)

theorem subsystem_assembly {base : LedgerSigns.Ledger Unit} (sector : SectorLedger base) :
 sector.ledger.value=sector.subsystemTotal .A+sector.subsystemTotal .B+sector.subsystemTotal .C := by
 rw [assembly_total]
 simp only [eventSum,Fintype.sum_prod_type]
 change base.baseline+(∑ s : Subsystem,∑ p : Pillar,(sector.entry s p).events.net)=_
 have hs (f : Subsystem → ℝ) : (∑ s,f s)=f .A+f .B+f .C := by
   change (∑ s∈({Subsystem.A,.B,.C} : Finset Subsystem),f s)=_
   simp [add_assoc]
 rw [hs]
 simp only [SectorLedger.subsystemTotal,eventSum,ite_true,ite_false,reduceCtorEq,zero_add]
 ring

theorem capacity_baseline (name : String) (baseline amount : ℝ) (hb : 0≤baseline) (ha : 0≤amount)
 (sector : SectorLedger (SectorCapacity.capacityLedger name baseline amount hb ha)) :
 sector.ledger.baselineName=name ∧ sector.ledger.baseline=baseline ∧
 ((sector.entry .A .capacity).events).net=amount := by
 refine ⟨rfl,rfl,?_⟩
 have h := congrArg LedgerSigns.Entry.net sector.capacity_once
 simpa [Entry.raw,Entry.net,SectorCapacity.capacityLedger,SectorCapacity.provisionEntry,LedgerSigns.Entry.net] using h

/-- Open physical propositions supplied by an application. This record names
the proof obligations; it does not assert or invent their mechanisms. -/
structure OpenMechanisms where
 heldConeOccupation : Prop
 recordExecutionAndWR : Prop
 colourIsolation : Prop
 interfaceAndConjugateExecution : Prop
 commonClockAndEventPricing : Prop
 disjointPrimitiveOwnership : Prop

/-- Assembly readiness separates typed bookkeeping from these physical
admissions, the two mass identifications and the optional VEV calibration. -/
structure AssemblyReady {base : LedgerSigns.Ledger Unit} (sector : SectorLedger base)
 (openInputs : OpenMechanisms) (phase y B alpha : ℝ) : Prop where
 heldCone : openInputs.heldConeOccupation
 record : openInputs.recordExecutionAndWR
 colour : openInputs.colourIsolation
 interface : openInputs.interfaceAndConjugateExecution
 currency : openInputs.commonClockAndEventPricing
 ownership : openInputs.disjointPrimitiveOwnership
 mode : ModeLedgerIdentification (sector.subsystemTotal .A) phase
 consistency : MassConsistency (sector.subsystemTotal .A) y B
 budget : LinkEventBudget B alpha

/-- Audit of ALL remaining admissions in this interface. This iff is a
requirements list, not a derivation of physical assembly from typing alone. -/
theorem assembly_requirements {base : LedgerSigns.Ledger Unit} (sector : SectorLedger base)
 (o : OpenMechanisms) (phase y B alpha : ℝ) :
 AssemblyReady sector o phase y B alpha ↔
 o.heldConeOccupation ∧ o.recordExecutionAndWR ∧ o.colourIsolation ∧
 o.interfaceAndConjugateExecution ∧ o.commonClockAndEventPricing ∧ o.disjointPrimitiveOwnership ∧
 ModeLedgerIdentification (sector.subsystemTotal .A) phase ∧ MassConsistency (sector.subsystemTotal .A) y B ∧ LinkEventBudget B alpha := by
 constructor
 · intro h; exact ⟨h.heldCone,h.record,h.colour,h.interface,h.currency,h.ownership,h.mode,h.consistency,h.budget⟩
 · rintro ⟨hc,hr,hb,hi,hu,ho,hm,hs,hv⟩
   exact ⟨hc,hr,hb,hi,hu,ho,hm,hs,hv⟩

theorem A_governor {cost : ℕ → ℝ} {floor budget : ℝ} {depth : ℕ}
 (hf : 0<floor) (hc : ∀ i<depth,floor≤cost i)
 (hb : ∑ i∈Finset.range depth,cost i≤budget) :
 depth≤SectorCapacity.maxPaidDepth budget floor := SectorCapacity.depth_le hf hc hb

theorem C_governor {y s l : ℝ} (hs : 0<s) (hl : 0<l)
 (hy : MassInterface.CouplingReadout y s l) : y≤1 := (MassInterface.coupling_bounds hs hl hy).2.1

/-- A consistent mode must fit its link budget; this does not identify that
budget with the separate hierarchy budget unless its named conversion holds. -/
theorem consistent_governor {M_A y B s l : ℝ} (h : MassConsistency M_A y B)
 (hB : 0<B) (hs : 0<s) (hl : 0<l) (hy : MassInterface.CouplingReadout y s l) :
 M_A≤B := (consistent_coupling h hB).2.1 (C_governor hs hl hy)

end PMFermionConstants.SectorCurrency
