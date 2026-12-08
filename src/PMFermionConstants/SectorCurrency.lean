import PMFermionConstants.MassInterfaceTransmission
import PMFermionConstants.MassInterfaceCavity
import PMAction.MassCurrency
import PMFermionConstants.LinkBudget
/-!
# Event currency

Every ledger entry is tagged with its unit (`UnitTag`, `Quantity`, `Entry`) and converted to events
before it is added: phase per tick or refresh (`tickPhase`, `refreshPhase`), held cells
(`heldCells`), payload (`payloadCost`, `retainedPayload`, `retained_payload_full`), reflection
(`reflectedCost`) and coupling (`couplingMass`).
-/
noncomputable section
namespace PMFermionConstants.SectorCurrency
open PMElementaryParticles
open PMSubstrate PMSubstrate.E8Values
open PMSubstrate.OccupancyCost

inductive UnitTag | phaseTick | phaseRefresh | cell | payload | reflection | coupling | events | metadata
 deriving DecidableEq, Repr

structure Quantity (unit : UnitTag) where
 amount : ℝ

/-- Provision and saving magnitudes in ONE tag. No heterogeneous addition. -/
structure Entry (unit : UnitTag) where
 provision : Quantity unit
 saving : Quantity unit
 provision_nonneg : 0≤provision.amount
 saving_nonneg : 0≤saving.amount

def Entry.net (e : Entry .events) : ℝ := e.provision.amount-e.saving.amount

def tickPhase (q : Quantity .phaseTick) : Quantity .events := ⟨massEvents q.amount⟩
def refreshPhase (q : Quantity .phaseRefresh) : Quantity .events := ⟨massEvents (q.amount/(Delta:ℝ))⟩

def heldCells (q : Quantity .cell) : Quantity .events := ⟨q.amount*cost oneCell⟩

/-- Deliver the supplied event load under uniform payload accounting. This
is not a theorem that a static register fraction is physical time availability. -/
def payloadCost (load : Quantity .events) (f : Quantity .payload) : Quantity .events :=
 ⟨load.amount/f.amount⟩

/-- Same one-cell, uniform retained-weight model as ColourRecord, no cutoff. -/
def retainedPayload (w : ℝ) : ℝ := 1-w/(RM:ℝ)

theorem retained_payload_full : retainedPayload 1=overhead := by
 norm_num [retainedPayload,overhead,RM_eq]

/-- Reflection requires a carried event load, not an addition of a fraction. -/
def reflectedCost (P : Quantity .events) (a : Quantity .reflection) (legs : ℕ) : Quantity .events :=
 ⟨(legs:ℝ)*P.amount*a.amount/(1-a.amount)⟩

def couplingMass (t : Quantity .coupling) (budget : Quantity .events) : Quantity .events :=
 ⟨t.amount*budget.amount⟩

end PMFermionConstants.SectorCurrency
