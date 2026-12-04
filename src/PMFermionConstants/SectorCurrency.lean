import PMFermionConstants.MassInterface
import PMAction.MassCurrency

/-!
# Currency inventory for the three subsystems

| Producer / entry | Native unit | Event rule / remaining admission |
| SectorCapacity.lineCapacity, allocations | principal phase rad/refresh, read in events | massEvents; independent-line and physical-work admission |
| SectorCapacity labelled cones / tier_partition | held events or cells, per TierLadder | unit held-event price or cell cost; occupation remains named |
| SectorCapacity.capacityLedger / depth costs | supplied resource amounts | common event-price admission |
| SectorMap required/parent/intersection references | finite identities, metadata states | ReferenceCost in events; ownership and sharing named |
| SectorMap sharing / fresh costs | supplied maintenance resource | event-price and refresh-clock admission |
| SectorMargin refreshCost, ColourRecord correction | tau * price * W/R | correction price in events, same refresh; W/R and gain contract named |
| ColourRecord reserved reference | cell / word | OccupancyCost.cost_oneCell; physical grid/word admission |
| ColourRecord payload / expectedPayload | dimensionless payload fraction | carried events divided by fraction; retention remains a weight |
| MassInterface transmission / reflected load | fraction / carried load times fraction | event load and repeated-handling price admission |
| MassInterface amplitude / cavity / CouplingReadout | dimensionless amplitude / coupling | y times an event link budget, named mass reading |
| MassInterface per_leg_series / leakDraw | dimensionless series or priced load | event load, legs and retention/clock admission |
| MassInterface Protocol / Margin / interfaceLedger | supplied work, savings, reserve | event pricing, actual baseline savings and unused reserve only |

No dimensionless fraction is a mass. Quantity has no coercion between tags;
only event entries can be summed. phaseTick is the argument of massEvents,
while phaseRefresh is already the additive refresh total. None of these
conversion identities admits a physical mode, cell occupation, time measure,
pricing execution or dimensional VEV calibration by itself.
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

def eventSum {ι : Type*} [Fintype ι] (entries : ι → Entry .events) : ℝ :=
 ∑ i,(entries i).net

theorem dimensionless_not_events :
 UnitTag.payload≠.events ∧ UnitTag.reflection≠.events ∧ UnitTag.coupling≠.events := by
 decide +kernel

def tickPhase (q : Quantity .phaseTick) : Quantity .events := ⟨massEvents q.amount⟩
def refreshPhase (q : Quantity .phaseRefresh) : Quantity .events := ⟨massEvents (q.amount/(Delta:ℝ))⟩

theorem tick_phase_add (a b : ℝ) :
 (tickPhase ⟨a+b⟩).amount=(tickPhase ⟨a⟩).amount+(tickPhase ⟨b⟩).amount := by
 simp only [tickPhase,massEvents_eq]; ring

theorem refresh_phase_events (a : ℝ) : (refreshPhase ⟨a⟩).amount=a := by
 simp only [refreshPhase,massEvents_eq,Delta_eq]
 ring

theorem refresh_phase_add (a b : ℝ) :
 (refreshPhase ⟨a+b⟩).amount=(refreshPhase ⟨a⟩).amount+(refreshPhase ⟨b⟩).amount := by
 simp only [refresh_phase_events]

def heldCells (q : Quantity .cell) : Quantity .events := ⟨q.amount*cost oneCell⟩

theorem cell_events (cells : ℝ) : (heldCells ⟨cells⟩).amount=cells*causalCoupling⁻¹ := by
 simp only [heldCells,cost_oneCell_eq_inverse_coupling]

theorem natural_cells (cells : ℕ) :
 (heldCells ⟨cells⟩).amount=cost (OccupancyCost.cells cells 0) := by
 rw [heldCells,cost_cells,←cost_oneCell]
 simp

/-- Deliver the supplied event load under uniform payload accounting. This
is not a theorem that a static register fraction is physical time availability. -/
def payloadCost (load : Quantity .events) (f : Quantity .payload) : Quantity .events :=
 ⟨load.amount/f.amount⟩

theorem payload_provision {P f : ℝ} (hP : 0≤P) (hf : 0<f) (hf1 : f≤1) :
 0≤P*(1/f-1) ∧ P/f=P+P*(1/f-1) := by
 constructor
 · have : 1≤1/f := (le_div_iff₀ hf).2 (by simpa using hf1)
   exact mul_nonneg hP (by linarith)
 · ring

/-- Same one-cell, uniform retained-weight model as ColourRecord, no cutoff. -/
def retainedPayload (w : ℝ) : ℝ := 1-w/(RM:ℝ)

theorem retained_payload_bounds {w : ℝ} (hw : 0≤w) (hw1 : w≤1) :
 0<retainedPayload w ∧ retainedPayload w≤1 := by
 norm_num [retainedPayload,RM_eq] at *
 constructor <;> linarith

theorem retained_payload_antitone : Antitone retainedPayload := by
 intro a b hab
 unfold retainedPayload
 have h := div_le_div_of_nonneg_right hab (show 0≤(RM:ℝ) by norm_num [RM_eq])
 linarith

theorem retained_payload_full : retainedPayload 1=overhead := by
 norm_num [retainedPayload,overhead,RM_eq]

theorem retained_payload_expected (Gamma r : ℝ) :
 retainedPayload (PersistenceMechanics.Rates.survive Gamma (1/r))=ColourRecord.expectedPayload Gamma r := rfl

theorem retained_cost_monotone {P a b : ℝ} (hP : 0≤P) (ha : 0≤a)
 (hab : a≤b) (hb : b≤1) : P/retainedPayload a≤P/retainedPayload b := by
 exact div_le_div_of_nonneg_left hP (retained_payload_bounds (ha.trans hab) hb).1
   (retained_payload_antitone hab)

/-- Reflection requires a carried event load, not an addition of a fraction. -/
def reflectedCost (P : Quantity .events) (a : Quantity .reflection) (legs : ℕ) : Quantity .events :=
 ⟨(legs:ℝ)*P.amount*a.amount/(1-a.amount)⟩

theorem reflected_events (P a : ℝ) (legs : ℕ) (ha : 0≤a) (ha1 : a<1) :
 (reflectedCost ⟨P⟩ ⟨a⟩ legs).amount=
 ∑ _ : Fin legs,∑' n : ℕ,P*a^(n+1) := by
 rw [show (∑ _ : Fin legs,∑' n : ℕ,P*a^(n+1))=
   (legs:ℝ)*(P*(a/(1-a))) by
     simp only [tsum_mul_left,MassInterface.per_leg_series a ha ha1,Finset.sum_const,
       Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]]
 simp only [reflectedCost]
 ring

def couplingMass (t : Quantity .coupling) (budget : Quantity .events) : Quantity .events :=
 ⟨t.amount*budget.amount⟩

/-- Named calibration of the unsuppressed link in EVENT units. No numerical
Yukawa, absolute scale, occupied mode or electron calibration is selected. -/
def LinkEventBudget (B alpha : ℝ) : Prop :=
 B=PMConstants.ElectroweakE8.vevRatio alpha/Real.sqrt 2

theorem link_budget_positive {B alpha : ℝ} (h : LinkEventBudget B alpha) (ha : 0<alpha) : 0<B := by
 rw [h]
 exact div_pos (PMConstants.ElectroweakE8.ratio_pos ha) (Real.sqrt_pos.2 (by norm_num))

theorem coupling_event_reading (t B alpha : ℝ) (h : LinkEventBudget B alpha) :
 (couplingMass ⟨t⟩ ⟨B⟩).amount=t*(PMConstants.ElectroweakE8.vevRatio alpha/Real.sqrt 2) := by
 change t*B=_
 rw [h]

theorem reflected_provision {P a : ℝ} (hP : 0≤P) (ha : 0≤a) (ha1 : a<1) (legs : ℕ) :
 0≤(reflectedCost ⟨P⟩ ⟨a⟩ legs).amount := by
 exact div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hP) ha) (by linarith)

/-- Reuse the exact coherent principal-phase reading. Unwrapping the energy
requires MassCurrency.principal_energy_events and its branch hypotheses. -/
theorem coherent_phase_currency (E Evac : ℝ) :
 (tickPhase ⟨PMAction.AlignedRestPhase.eigenphase
   (Complex.exp (-Complex.I*(E:ℂ))*star (Complex.exp (-Complex.I*(Evac:ℂ))))⟩).amount=
 (Delta:ℝ)*PMAction.TwoStreamDispersion.restPhase (E-Evac) :=
 PMAction.MassCurrency.energy_events E Evac

end PMFermionConstants.SectorCurrency
