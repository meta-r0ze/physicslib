import PMFermionConstants.Localization

/-!
# Regulation provision counts coordinate-event pairs

One service per regulated coordinate and site, at the canonical unit event
price, is the named pricing reading. A single primitive jointly restoring
several coordinates would need its own sharing/coordination contract.
The full regulation provision is not the fresh-coordinate admission bill.
Parent-funded credits are separate baseline-relative accounts, unselected.
-/
noncomputable section
namespace PMFermionConstants.Localization
open PMElementaryParticles
open Finset PMSubstrate PMSubstrate.E8Values
open PersistencePremises.CausalCones PMSubstrate.ImpedanceTerms
open SupportDimension SectorCurrency

/-- Explicit execution identities: coordinate x regulated held event. -/
def regulationEvents {C : Type*} [DecidableEq C] (coordinates : Finset C)
 (reg : C → Tier → Finset Event) (n : Tier) : Finset (Σ _ : C, Event) :=
 coordinates.sigma fun c => reg c n

def provision {C : Type*} [DecidableEq C] (coordinates : Finset C)
 (reg : C → Tier → Finset Event) (n : Tier) : ℕ := ∑ c∈coordinates,(reg c n).card

theorem regulation_event_card {C : Type*} [DecidableEq C] (coordinates : Finset C)
 (reg : C → Tier → Finset Event) (n : Tier) :
 (regulationEvents coordinates reg n).card=provision coordinates reg n := card_sigma _ _

theorem regulation_currency {C : Type*} [DecidableEq C] (coordinates : Finset C)
 (reg : C → Tier → Finset Event) (n : Tier) :
 (provision coordinates reg n:ℝ)*OccupancyCost.cost {events := 1}=(provision coordinates reg n:ℝ) := by
 rw [OccupancyCost.cost_oneEvent,mul_one]

def leptonCoordinates : Finset Coordinate := univ\channels

/-- The raw ADDITIVE regulation account includes all previously introduced
coordinates on their owned support regions, not only the frontier's labels. -/
theorem isolated_provisions {shape : Shape} {boundary : Option ClosedSurface}
 {reg : Coordinate → Tier → Finset Event}
 (h : LocalizationByBoundary shape boundary leptonSupport reg) (hb : boundary.isSome=true) :
 provision leptonCoordinates reg 0=1 ∧
 provision leptonCoordinates reg 1=1+sigma*Delta ∧
 provision leptonCoordinates reg 2=1+sigma*Delta+chi*Delta^2 := by
 have he (n : Tier) : provision leptonCoordinates reg n=
   ∑ c∈leptonCoordinates,if leptonSupport c≤n then
    (if kind c=.count ∨ kind c=.channel then 1 else if kind c=.configuration then Delta else Delta^2) else 0 := by
   apply sum_congr rfl
   intro c hc
   exact lepton_reg_count h hb c n
 rw [he 0,he 1,he 2]
 decide +kernel

theorem colour_provision {shape : Shape} {reg : Fin D → Tier → Finset Event}
 (h : LocalizationByBoundary shape none (fun _ => 0) reg) (n : Tier) :
 provision univ reg n=D*coneCount shape n := by
 unfold provision
 have he : ∀ c : Fin D,(reg c n).card=coneCount shape n := fun c =>
   delocalized_card h (fun _ => rfl) c n
 simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]

theorem colour_row {shape : Shape} {reg : Fin D → Tier → Finset Event}
 (h : LocalizationByBoundary shape none (fun _ => 0) reg) :
 provision univ reg 0=D ∧ provision univ reg 1=D*Delta ∧ provision univ reg 2=D*Delta^2 := by
 rw [colour_provision h 0,colour_provision h 1,colour_provision h 2,
   (cone_counts shape).1,(cone_counts shape).2.1,(cone_counts shape).2.2,mul_one]
 exact ⟨rfl,rfl,rfl⟩

/-- The colour reference is STILL stored in one named cell. Localization is
another field: no premise identifies its entire regulation domain with storage. -/
theorem single_site_storage_compatible {C : Type*} (shape : Shape)
 (boundary : Option ClosedSurface) (support : C → Tier)
 (cell : PMConstants.General.ReferenceCapacity.Grid) :
 ∃ stored : PMConstants.General.ReferenceCapacity.Grid → RecordEncoding.Axes,
 ∃ reg : C → Tier → Finset Event,
 ColourRecord.ReferenceCellIdentification cell stored ∧
 ({cell} : Finset PMConstants.General.ReferenceCapacity.Grid).card=1 ∧
 LocalizationByBoundary shape boundary support reg := by
 exact ⟨fun _ => RecordEncoding.colourSymmetric,geometricRegion shape boundary support,rfl,
   card_singleton _,geometric_localization shape boundary support⟩

/-- Actual nonempty regulation regions, independent of their site counts. -/
def regulatedCoordinates {C : Type*} [DecidableEq C] (coordinates : Finset C)
 (reg : C → Tier → Finset Event) (n : Tier) : Finset C :=
 coordinates.filter fun c => (reg c n).Nonempty

theorem regulated_coordinates {C : Type*} [DecidableEq C] {shape : Shape} {boundary : Option ClosedSurface}
 {support : C → Tier} {reg : C → Tier → Finset Event}
 (h : LocalizationByBoundary shape boundary support reg) (coordinates : Finset C) (n : Tier) :
 regulatedCoordinates coordinates reg n=coordinates.filter (fun c => support c≤n) := by
 ext c
 simp only [regulatedCoordinates,mem_filter,region_nonempty_iff h]

def leptonLegs (n : Tier) : ℕ :=
 (leptonCoordinates.filter fun c => leptonSupport c≤n).card

def leptonLegsWithoutUnit (n : Tier) : ℕ :=
 ((leptonCoordinates.filter fun c => leptonSupport c≤n)\unitCoordinates).card

theorem leg_probes :
 (List.ofFn fun n : Fin 3 => leptonLegs ⟨n.val,by omega⟩)=[1,1+sigma,1+sigma+chi] ∧
 (List.ofFn fun n : Fin 3 => leptonLegsWithoutUnit ⟨n.val,by omega⟩)=[0,sigma,sigma+chi] ∧
 (univ : Finset (Fin D)).card=D := by decide +kernel

/-- The D-axis frame has no separate held-unit label. These probes either
append that extra unit or omit it; neither subtracts direction zero as if it
were a unit label. No physical leg-count or Toll law is selected. -/
def colourLegCoordinates : Finset (Unit ⊕ Fin D) := univ.image Sum.inr

theorem colour_leg_probe :
 (({Sum.inl ()} : Finset (Unit ⊕ Fin D))∪colourLegCoordinates).card=1+D ∧
 colourLegCoordinates.card=D := by decide +kernel

/-- Quantity is an event provision only under the coordinate-site service
and occupied-mode/phase currency admission. No second mass is defined. -/
def regulationSlot {C : Type*} [DecidableEq C] (coordinates : Finset C)
 (reg : C → Tier → Finset Event) (n : Tier) : SourcedEntry :=
 ⟨.native ⟨provision coordinates reg n⟩,.native ⟨0⟩,by simp only [EventSource.events]; positivity,le_rfl⟩

theorem slot_value {C : Type*} [DecidableEq C] (coordinates : Finset C)
 (reg : C → Tier → Finset Event) (n : Tier) :
 (regulationSlot coordinates reg n).events.net=(provision coordinates reg n:ℝ) := by
 simp [regulationSlot,SourcedEntry.events,Entry.net,EventSource.events]

/-- Replace ONLY A Capacity. The other seventeen entries remain supplied;
the coupling readout is not automatically a second expenditure. -/
def fillA {C : Type*} [DecidableEq C] (coordinates : Finset C)
 (reg : C → Tier → Finset Event) (n : Tier)
 (other : Subsystem → Pillar → SourcedEntry) : Subsystem → Pillar → SourcedEntry :=
 fun subsystem pillar => if subsystem=.A ∧ pillar=.capacity then regulationSlot coordinates reg n else other subsystem pillar

theorem localized_A_value {C : Type*} [DecidableEq C] (coordinates : Finset C)
 (reg : C → Tier → Finset Event) (n : Tier)
 (other : Subsystem → Pillar → SourcedEntry) :
 (fillA coordinates reg n other .A .capacity).events.net=(provision coordinates reg n:ℝ) := by
 simpa [fillA] using slot_value coordinates reg n

theorem other_slots_supplied {C : Type*} [DecidableEq C] (coordinates : Finset C)
 (reg : C → Tier → Finset Event) (n : Tier) (other : Subsystem → Pillar → SourcedEntry)
 (s : Subsystem) (p : Pillar) (h : ¬(s=.A ∧ p=.capacity)) :
 fillA coordinates reg n other s p=other s p := by simp [fillA,h]

end PMFermionConstants.Localization
