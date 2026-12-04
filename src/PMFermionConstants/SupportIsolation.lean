import PMFermionConstants.SupportDimension
import PMElementaryParticles.Catalogue

/-!
# Isolation, boundary ownership and cadence: remaining links

IsolatedColourPremise excludes a non-singlet from the supplied isolated-
persistent predicate. BoundaryPostulate is a property of a ClosedSurface;
it does not assert that ONLY isolated-persistent objects can own a boundary.
The missing converse is BoundaryOwnershipIdentification. Under that explicit
identification, and the record-to-boundary support link, colour has no Euler
increment. Removing a +2 configuration extension likewise needs an ownership
link; the Fin-5 hop register has no spatial/boundary sublabels attached.

The existing four-row mixture and one-cell reference are availability and
storage statements. Own cadence on that grid supplies no counted execution.
One or D row services can accompany the same clock/reference/mixture. Neither
is identified with physical carrier multiplicity. Colour k remains free until
a tier-indexed, parent-relative displacement/service map is supplied.

A Capacity is filled from the admitted fresh support count in canonical event
units. No unique support or k is selected; the eighteen-slot mechanism status
therefore stays conditional for A Capacity. No declared multiplicity is used.
-/
noncomputable section
namespace PMFermionConstants.SupportIsolation
open PMElementaryParticles
open Finset PMSubstrate PMSubstrate.E8Values
open PMSubstrate.ImpedanceTerms PMConstants.General.ReferenceCapacity
open SupportDimension SectorCurrency

/-- Catalogue's actual consequence, with the supplied predicate interpreted
as isolated persistence by the application. -/
theorem coloured_not_isolated {isolatedPersistent : Catalogue.Object → Prop}
 (h : Catalogue.IsolatedColourPremise isolatedPersistent) {o : Catalogue.Object}
 (hc : ¬Catalogue.colourSinglet o) : ¬isolatedPersistent o := fun hi => hc (h o hi)

/-- [Named ownership identification] This converse does NOT follow from a
postulate imposed on boundaries of isolated persistent defects. -/
def BoundaryOwnershipIdentification (isolatedPersistent : Catalogue.Object → Prop)
 (ownBoundary : Catalogue.Object → Option ClosedSurface) : Prop :=
 ∀ o,(ownBoundary o).isSome=true → isolatedPersistent o

theorem colour_no_owned_boundary {isolatedPersistent : Catalogue.Object → Prop}
 {ownBoundary : Catalogue.Object → Option ClosedSurface}
 (hc : Catalogue.IsolatedColourPremise isolatedPersistent)
 (hb : BoundaryOwnershipIdentification isolatedPersistent ownBoundary)
 {o : Catalogue.Object} (ho : ¬Catalogue.colourSinglet o) : ownBoundary o=none := by
 cases he : ownBoundary o with
 | none => rfl
 | some S => exact False.elim (coloured_not_isolated hc ho (hb o (by simp [he])))

/-- Countermodel to the ownership inference from the original premises. -/
theorem isolation_does_not_forbid_surface :
 Catalogue.IsolatedColourPremise (fun _ => False) ∧
 ∃ o : Catalogue.Object,¬Catalogue.colourSinglet o ∧
 (some (.orientable 0) : Option ClosedSurface).isSome=true ∧
 Derived.BoundaryPostulate (.orientable 0) := by
 refine ⟨fun _ h => False.elim h,?_⟩
 have hx : ∃ o : Catalogue.Object,¬Catalogue.colourSinglet o := by decide +kernel
 obtain ⟨o,ho⟩ := hx
 exact ⟨o,ho,rfl,Derived.boundary_witness⟩

/-- [Named physical support link] A record's Euler coordinate belongs to
its OWN boundary; the generic SupportRule alone need not say whose it is. -/
def EulerOwnershipIdentification (ownBoundary : Catalogue.Object → Option ClosedSurface)
 (increment : Catalogue.Object → Increment) : Prop :=
 ∀ o n c,c∈increment o n → kind c=.boundary → (ownBoundary o).isSome=true

theorem colour_no_chi {isolatedPersistent : Catalogue.Object → Prop}
 {ownBoundary : Catalogue.Object → Option ClosedSurface} {increment : Catalogue.Object → Increment}
 (hc : Catalogue.IsolatedColourPremise isolatedPersistent)
 (hb : BoundaryOwnershipIdentification isolatedPersistent ownBoundary)
 (he : EulerOwnershipIdentification ownBoundary increment)
 {o : Catalogue.Object} (ho : ¬Catalogue.colourSinglet o) (n : ℕ) :
 ((fresh channels (increment o) n).filter fun c => kind c=.boundary).card=0 := by
 apply card_eq_zero.2
 apply filter_eq_empty_iff.2
 intro c hm hk
 have hn := colour_no_owned_boundary hc hb ho
 have hh := he o n c (mem_sdiff.1 hm).1 hk
 simp [hn] at hh

/-- [Named configuration ownership link] No particular two Fin-5 labels
are selected by this abstract extension predicate. -/
def ConfigurationExtensionIdentification (ownBoundary : Catalogue.Object → Option ClosedSurface)
 (hasBoundaryExtension : Catalogue.Object → Prop) : Prop :=
 ∀ o,hasBoundaryExtension o → (ownBoundary o).isSome=true

theorem colour_no_boundary_extension {isolatedPersistent : Catalogue.Object → Prop}
 {ownBoundary : Catalogue.Object → Option ClosedSurface} {extension : Catalogue.Object → Prop}
 (hc : Catalogue.IsolatedColourPremise isolatedPersistent)
 (hb : BoundaryOwnershipIdentification isolatedPersistent ownBoundary)
 (he : ConfigurationExtensionIdentification ownBoundary extension)
 {o : Catalogue.Object} (ho : ¬Catalogue.colourSinglet o) : ¬extension o := by
 intro h
 have hn := colour_no_owned_boundary hc hb ho
 have hh := he o h
 simp [hn] at hh

/-- Named grid/clock/storage identification. Independence from the parent
clock and the executed service law require their own physical admission. -/
def ColourCadenceIdentification (clock : Grid → Grid)
 (record : Grid → RecordEncoding.Axes) (cell : Grid) : Prop :=
 clock=gridTick ∧ ColourRecord.ReferenceCellIdentification cell record

def rowServices (phase : Fin Delta) : Finset Grid :=
 univ.image (fun d : Fin 4 => (d,phase))

theorem row_service_card (phase : Fin Delta) : (rowServices phase).card=D := by
 rw [rowServices,card_image_of_injective _ (by intro a b h; exact (Prod.mk.inj h).1)]
 norm_num [D_eq]

/-- Same cadence, reference cell and four-row mixture admit different service
counts. The missing object is an admitted counted, tier-indexed execution. -/
theorem cadence_not_count (cell : Grid) (phase : Fin Delta) :
 ColourCadenceIdentification gridTick (fun _ => RecordEncoding.colourSymmetric) cell ∧
 (∑ d : Fin 4,(1-PMConstants.AvailabilityAudit.hits (d,phase) cell/(Delta:ℝ)))/(D:ℝ)=overhead ∧
 Fintype.card {x : Grid // x≠cell}=RM-1 ∧
 ({((0 : Fin 4),phase)} : Finset Grid).card=1 ∧ (rowServices phase).card=D ∧ (1:ℕ)≠D := by
 refine ⟨⟨rfl,rfl⟩,ColourRecord.four_row_mixture phase cell,ColourRecord.payload_count cell,by simp,row_service_card phase,?_⟩
 norm_num [D_eq]

def SameLeptonRecordIdentification (electron neutrino : Increment) : Prop := electron=neutrino

theorem same_lepton_rows {electron neutrino : Increment}
 (h : SameLeptonRecordIdentification electron neutrino) (n : ℕ) :
 k channels electron n=k channels neutrino n := by rw [h]

theorem equal_rows_not_forced : k channels earliest 1≠k channels delayed 1 := by decide +kernel

/-- A typed count still needs the physical held-event/phase-price admission;
this constructor is an event account, not a new mass definition. -/
def capacitySlot (parent : Finset Coordinate) (increment : Increment) (n heldEvents : ℕ) : SourcedEntry :=
 ⟨.native ⟨(k parent increment n : ℝ)*(heldEvents:ℝ)⟩,.native ⟨0⟩,
   by simp only [EventSource.events]; positivity,le_rfl⟩

def CapacityIdentification (amount : ℝ) (parent : Finset Coordinate)
 (increment : Increment) (n heldEvents : ℕ) : Prop :=
 amount=(k parent increment n : ℝ)*(heldEvents:ℝ)

theorem capacity_value (parent : Finset Coordinate) (increment : Increment) (n heldEvents : ℕ) :
 (capacitySlot parent increment n heldEvents).events.net=(k parent increment n:ℝ)*(heldEvents:ℝ) := by
 simp [capacitySlot,SourcedEntry.events,Entry.net,EventSource.events]

theorem capacity_identified {amount : ℝ} {parent : Finset Coordinate} {increment : Increment} {n heldEvents : ℕ}
 (h : CapacityIdentification amount parent increment n heldEvents) :
 (capacitySlot parent increment n heldEvents).events.net=amount := (capacity_value _ _ _ _).trans h.symm

/-- Reuse the exclusive held-execution placement. All other physical entries,
its baseline, and the selection of an actual support map remain supplied. -/
def fillA (parent : Finset Coordinate) (increment : Increment) (n heldEvents : ℕ)
 (B : ℝ) (hB : 0≤B) (other : Subsystem → Pillar → SourcedEntry) : Subsystem → Pillar → SourcedEntry :=
 LeadingSlots.fillLeading .heldExecution (capacitySlot parent increment n heldEvents) B hB other

theorem A_slot_value (parent : Finset Coordinate) (increment : Increment) (n heldEvents : ℕ)
 (B : ℝ) (hB : 0≤B) (other : Subsystem → Pillar → SourcedEntry) :
 (fillA parent increment n heldEvents B hB other .A .capacity).events.net=
 (k parent increment n:ℝ)*(heldEvents:ℝ) := capacity_value _ _ _ _

end PMFermionConstants.SupportIsolation
