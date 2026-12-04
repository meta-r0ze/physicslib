import PMFermionConstants.LeadingMultiplicity
import PMFermionConstants.SectorLedger

/-!
# Leading A/C slots: composition, then physical admissions

Zero reflected-load reserve plus admissibility and coupling/mass readouts
forces M=B. Zero retention only kills a WEIGHTED correction bill. The new
ReserveMarginIdentification explicitly identifies reserve with that bill;
without it a positive independent reserve remains consistent (counterexample).
No disturbance also admits zero correction, reusing SectorMargin.

The budget-level (tier-3) reading is saturation, not a two-spatial-dimensional
cone count. It needs no cone input. Saturation alone does not prove that no
cone is occupied. With the additional same-budget constraint M+extra<=B,
a nonnegative EXTRA held-cone charge is zero. The old all-cone TierLadder
extension remains only a conditional geometric audit, not the budget reading.

LeadingMultiplicity counts newly displaced, parent-unfixed hop coordinates.
The parent and cone-to-hop displacement map are not supplied by geometry or
gauge counts. A Capacity uses this named map and held-cone/event admission.
C Capacity is a B-event READOUT under saturation, not another B-event charge
on top of A. The mass-reading slots are alternatives describing the same mass;
assembly must count the execution once, as the final theorem enforces.
-/
noncomputable section
namespace PMFermionConstants.LeadingSlots
open PMElementaryParticles
open Finset PersistenceMechanics PMSubstrate PMSubstrate.E8Values
open SectorCurrency LeadingMultiplicity

/-- Saturated interface, composed directly from the existing two readouts. -/
theorem zero_reserve_mass {P reserve y s l M B : ℝ}
 (hP : 0<P) (hs : 0<s) (hl : 0<l) (hy : MassInterface.CouplingReadout y s l)
 (hz : MassInterface.ZeroReserveIdentification reserve)
 (ha : ImpedanceMatching.Admissible P reserve s l) (hm : MassConsistency M y B) : M=B := by
 have hu := (MassInterface.zero_reserve_readout hP hs hl hy hz ha).2
 change M=y*B at hm
 simpa only [hu,one_mul] using hm

/-- Named resource identification, distinct from reserve+spent=offered.
It is NOT derived from retention or from the amplitude readout. -/
def ReserveMarginIdentification (reserve w tau price W R : ℝ) : Prop :=
 reserve=w*SectorMargin.refreshCost tau price W R

theorem retention_zero_reserve {reserve w tau price W R : ℝ}
 (hw : w=0) (hi : ReserveMarginIdentification reserve w tau price W R) :
 w*SectorMargin.refreshCost tau price W R=0 ∧ reserve=0 := by
 change reserve=w*SectorMargin.refreshCost tau price W R at hi
 subst w
 simp_all

theorem zero_retention_saturation {P reserve w tau price W R y s l M B : ℝ}
 (hP : 0<P) (hs : 0<s) (hl : 0<l) (hy : MassInterface.CouplingReadout y s l)
 (hw : w=0) (hi : ReserveMarginIdentification reserve w tau price W R)
 (ha : ImpedanceMatching.Admissible P reserve s l) (hm : MassConsistency M y B) : M=B := by
 have hz := (retention_zero_reserve hw hi).2
 exact zero_reserve_mass hP hs hl hy hz ha hm

/-- Disturbance zero is an independent reason for zero correction; no
positive-gain W>0 assumption is imported into this endpoint. -/
theorem no_disturbance_margin (R price tau : ℝ) (hR : 0≤R) :
 MinimumMargin.Persistent 0 R 0 ∧ tau*MinimumMargin.correctionCost price 0=0 := by
 have h := SectorMargin.zero_disturbance R hR price
 exact ⟨h.1,by rw [h.2,mul_zero]⟩

/-- The previous reserve-funding balance allows a positive reserve at zero
retention: its allocation is independent unless the new link is admitted. -/
theorem zero_retention_not_zero_allocation (tau price W R : ℝ) :
 MassInterface.MarginReserveIdentification 1 1 0 tau price W R ∧ (1:ℝ)≠0 ∧
 (0:ℝ)*1+(0:ℝ)*0*SectorMargin.refreshCost tau price W R=(0:ℝ)*1 := by
 refine ⟨?_,by norm_num,?_⟩
 · simp [MassInterface.MarginReserveIdentification]
 · exact MassInterface.weighted_margin_balance (by simp [MassInterface.MarginReserveIdentification]) 0

/-- Budget-level reading (tier 3), not a held-cone definition. -/
def BudgetLevel (mass budget : ℝ) : Prop := mass=budget

theorem saturation_no_extra_charge {M B extra : ℝ} (hs : BudgetLevel M B)
 (he : 0≤extra) (hb : M+extra≤B) : extra=0 := by
 change M=B at hs
 linarith

/-- Coincident saturation and an occupied cone are logically compatible.
An extra cone CHARGE is excluded only by the explicit budget condition. -/
theorem saturation_does_not_exclude_geometry (shape : PersistencePremises.CausalCones.Shape) (B : ℝ) :
 BudgetLevel B B ∧ 0<(PersistencePremises.CausalCones.cone shape 2 Delta).card := by
 refine ⟨rfl,?_⟩
 cases shape
 · rw [(PersistencePremises.CausalCones.delta_counts .diamond).2.2.1]; norm_num
 · rw [(PersistencePremises.CausalCones.delta_counts .box).2.2.2]; norm_num

/-! Common ambient representation of the EXISTING cones, so the following
countermodels use the same point/worldline/spatial nesting. No new cone count. -/
open PersistencePremises.CausalCones

def timeLine (shape : Shape) (period : ℕ) : Finset (ℕ × ℤ) :=
 (cone shape 0 period).image fun p => (p.1,0)
def spatialCone (shape : Shape) (period : ℕ) : Finset (ℕ × ℤ) :=
 (cone shape 1 period).image fun p => (p.1,p.2.1)

theorem cone_nesting (shape : Shape) (period : ℕ) (hperiod : 0<period) :
 ({(0,0)} : Finset (ℕ × ℤ))⊆timeLine shape period ∧ timeLine shape period⊆spatialCone shape period := by
 constructor
 · intro p hp
   have he : p=(0,0) := mem_singleton.1 hp
   rw [he]
   apply mem_image.2
   refine ⟨(0,()),?_,rfl⟩
   rw [mem_cone]
   exact ⟨hperiod,by simp [radius]⟩
 · intro p hp
   change p∈(cone shape 0 period).image (fun q : ℕ × Coordinates 0 => (q.1,(0:ℤ))) at hp
   obtain ⟨⟨t,x⟩,hx,rfl⟩ := mem_image.1 hp
   have ht := ((mem_cone shape 0 period t x).1 hx).1
   apply mem_image.2
   refine ⟨(t,(0,())),?_,rfl⟩
   rw [mem_cone]
   exact ⟨ht,by cases shape <;> simp [radius]⟩

theorem spatial_two_sides (shape : Shape) (period : ℕ) (hperiod : 1<period) :
 (1,(-1:ℤ))∈spatialCone shape period ∧ (1,(1:ℤ))∈spatialCone shape period ∧
 (1,(-1:ℤ))∉timeLine shape period ∧ (1,(1:ℤ))∉timeLine shape period := by
 have hm (x : ℤ) (hx : x.natAbs≤1) : (1,x)∈spatialCone shape period := by
   change (1,x)∈(cone shape 1 period).image (fun q : ℕ × Coordinates 1 => (q.1,q.2.1))
   apply mem_image.2
   refine ⟨(1,(x,())),?_,rfl⟩
   rw [mem_cone]
   refine ⟨hperiod,?_⟩
   cases shape <;> simpa [radius] using hx
 have hn (x : ℤ) (hx : x≠0) : (1,x)∉timeLine shape period := by
   intro h
   change (1,x)∈(cone shape 0 period).image (fun q : ℕ × Coordinates 0 => (q.1,(0:ℤ))) at h
   obtain ⟨q,hq,he⟩ := mem_image.1 h
   exact hx (congrArg Prod.snd he).symm
 exact ⟨hm (-1) (by norm_num),hm 1 (by norm_num),hn (-1) (by norm_num),hn 1 (by norm_num)⟩

/-- Named physical occupancy/price bridge for lower-tier held cones. The
multiplicity is a NEW-label count, with no declared particle table consumed. -/
def LeadingCapacityIdentification (amount : ℝ) (parent : Finset PMConstants.RegulatoryLabels.Label)
 (assignment : SupportAssignment) (kind : RecordKind) (n : Fin 3) (heldEvents : ℕ) : Prop :=
 amount=(newMultiplicity parent assignment kind n : ℝ)*(heldEvents:ℝ)

def leadingCapacitySource (parent : Finset PMConstants.RegulatoryLabels.Label)
 (assignment : SupportAssignment) (kind : RecordKind) (n : Fin 3) (heldEvents : ℕ) : EventSource :=
 .native ⟨(newMultiplicity parent assignment kind n : ℝ)*(heldEvents:ℝ)⟩

def aCapacity (parent : Finset PMConstants.RegulatoryLabels.Label)
 (assignment : SupportAssignment) (kind : RecordKind) (n : Fin 3) (heldEvents : ℕ) : SourcedEntry :=
 ⟨leadingCapacitySource parent assignment kind n heldEvents,.native ⟨0⟩,
   by simp only [leadingCapacitySource,EventSource.events]; positivity,le_rfl⟩

/-- C's B-event mass readout. Use as a mass reading, not as an additional
primitive expenditure after A has already priced the same mass. -/
def saturatedCapacity (B : ℝ) (hB : 0≤B) : SourcedEntry :=
 ⟨.coupling ⟨1⟩ ⟨B⟩,.native ⟨0⟩,by simpa [EventSource.events,couplingMass] using hB,le_rfl⟩

theorem leading_A_value (parent : Finset PMConstants.RegulatoryLabels.Label)
 (assignment : SupportAssignment) (kind : RecordKind) (n : Fin 3) (heldEvents : ℕ) :
 (aCapacity parent assignment kind n heldEvents).events.net=
 (newMultiplicity parent assignment kind n:ℝ)*(heldEvents:ℝ) := by
 simp [aCapacity,leadingCapacitySource,SourcedEntry.events,Entry.net,EventSource.events]

theorem identified_A_value {amount : ℝ} {parent : Finset PMConstants.RegulatoryLabels.Label}
 {assignment : SupportAssignment} {kind : RecordKind} {n : Fin 3} {heldEvents : ℕ}
 (h : LeadingCapacityIdentification amount parent assignment kind n heldEvents) :
 (aCapacity parent assignment kind n heldEvents).events.net=amount :=
 (leading_A_value _ _ _ _ _).trans h.symm

theorem saturated_C_value (B : ℝ) (hB : 0≤B) : (saturatedCapacity B hB).events.net=B := by
 simp [saturatedCapacity,SourcedEntry.events,Entry.net,EventSource.events,couplingMass]

def zeroEntry : SourcedEntry := ⟨.native ⟨0⟩,.native ⟨0⟩,le_rfl,le_rfl⟩

/-- Named exclusive booking: a held-execution leading charge OR a saturated
budget charge. This selects no sector or particle for either branch. -/
inductive CapacityPlacement | heldExecution | saturatedInterface deriving DecidableEq

/-- Fill the two leading slots, keep EVERY other slot supplied. In the held
branch C is only the already-accounted mass readout; in the saturated branch
there is no extra A-cone charge in the same budget (saturation_no_extra_charge).
This exclusive ownership is a named admission, not a consequence of labels. -/
def fillLeading (placement : CapacityPlacement)
 (a : SourcedEntry) (B : ℝ) (hB : 0≤B) (other : Subsystem → Pillar → SourcedEntry) :
 Subsystem → Pillar → SourcedEntry := fun subsystem pillar =>
 match subsystem,pillar with
 | .A,.capacity => match placement with | .heldExecution => a | .saturatedInterface => zeroEntry
 | .C,.capacity => match placement with | .heldExecution => zeroEntry | .saturatedInterface => saturatedCapacity B hB
 | _,_ => other subsystem pillar

theorem filled_leading_values (a : SourcedEntry) (B : ℝ) (hB : 0≤B)
 (other : Subsystem → Pillar → SourcedEntry) :
 ((fillLeading .heldExecution a B hB other .A .capacity).events.net,
  (fillLeading .heldExecution a B hB other .C .capacity).events.net)=(a.events.net,0) ∧
 ((fillLeading .saturatedInterface a B hB other .A .capacity).events.net,
  (fillLeading .saturatedInterface a B hB other .C .capacity).events.net)=(0,B) := by
 simp [fillLeading,zeroEntry,saturatedCapacity,SourcedEntry.events,Entry.net,EventSource.events,couplingMass]

/-- A real SectorLedger still requires its exact baseline and funded savings.
Supplying these proofs is not a derivation of the other sixteen mechanisms. -/
def assembleLeading {base : LedgerSigns.Ledger Unit}
 (placement : CapacityPlacement) (a : SourcedEntry) (B : ℝ) (hB : 0≤B)
 (other : Subsystem → Pillar → SourcedEntry)
 (hA : ((fillLeading placement a B hB other .A .capacity).events).raw=base.entry ())
 (hf : (∑ i : Subsystem × Pillar,(fillLeading placement a B hB other i.1 i.2).saving.events.amount)≤
   base.baseline+∑ i : Subsystem × Pillar,(fillLeading placement a B hB other i.1 i.2).provision.events.amount) :
 SectorLedger base := ⟨fillLeading placement a B hB other,hA,hf⟩

/-- Status of the mechanism, not a claim that its event bill is numerically
fixed. In particular a Governor bound does not price Governor transitions. -/
inductive SlotStatus | derived | derivedUnderNamedInput | supplied deriving DecidableEq

def slotStatus : Subsystem → Pillar → SlotStatus
 | .A,.governor | .C,.governor => .derived
 | .A,.capacity | .A,.map | .A,.margin
 | .B,.capacity | .B,.map | .B,.margin
 | .C,.capacity | .C,.margin | .C,.protocol | .C,.toll => .derivedUnderNamedInput
 | _,_ => .supplied

theorem scoreboard_size : Fintype.card (Subsystem × Pillar)=18 := by decide +kernel

theorem other_slots_unchanged (placement : CapacityPlacement) (a : SourcedEntry)
 (B : ℝ) (hB : 0≤B) (other : Subsystem → Pillar → SourcedEntry)
 (s : Subsystem) (p : Pillar) (h : ¬(s=.A ∧ p=.capacity) ∧ ¬(s=.C ∧ p=.capacity)) :
 fillLeading placement a B hB other s p=other s p := by
 cases s <;> cases p <;> simp_all [fillLeading]

/-- Two readouts of the same nonzero mass cannot both be booked as fresh
Capacity provisions without double-counting it. Baseline-relative C adds zero
for this already-booked readout, not a second B. Other C costs remain supplied. -/
theorem duplicate_readout {A B : ℝ} (h : BudgetLevel A B) (hB : 0<B) :
 A+B=2*B ∧ A+B≠A := by
 change A=B at h
 constructor <;> nlinarith

end PMFermionConstants.LeadingSlots
