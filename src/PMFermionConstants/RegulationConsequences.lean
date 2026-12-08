import PMFermionConstants.RegulationForcing
import PMElementaryParticles.ChannelPlacement
/-!
# Termination, retained records, colour counts and the A slot

The forcing theorem fixes fresh regulation. Raw records can retain previously
paid coordinates, so raw equality with earliest is false. The Economy contract
prices actual new event instances. An empty fresh
coordinate set implies zero coordinate-ADMISSION price only; it does not
imply zero periodic regulation over an expanding region. A physical claim that
the only remaining branch is saturation also needs the two-branch placement
admission; the theorem below states exactly the existing model scope.

For colour, unequal clock maps alone do not prove zero time subtraction.
With no owned boundary (EP `ColourConfinement.coloured_support_unbounded`) and no parent time
subtracted, the configuration reading gives D (`colour_configuration_D`). A fully displaceable unanchored D-coordinate frame
needs D regulated coordinates, but if they are all regulated at tier zero,
NESTED fresh counts are D,0,0,..., not D at every tier. A per-tier D law must
mean total regulation, or use distinct tier-indexed records/identities. The
missing physical frame, readout and reset/execution map is not supplied here.
-/
noncomputable section
namespace PMFermionConstants.RegulationForcing
open PMElementaryParticles
open Finset PMSubstrate PMSubstrate.E8Values SupportDimension
open SectorCurrency PMConstants.RegulatoryLabels

/-- Retain every eligible non-parent coordinate, including already paid ones. -/
def retained : Increment := fun n => eligible geometricDimension id n\channels

section Forced
variable {dim : Invariant → ℕ} {held : ℕ → ℕ}
 {surface : ℕ → Option PMSubstrate.ImpedanceTerms.ClosedSurface} {increment admitted : Increment}
 (ht : SupportTyping dim) (hd : ConeDimensionIdentification held) (hs : SupportRule dim held surface increment)
 (ha : SupportedDisplaceable dim held admitted) (hp : TierPersistence channels increment admitted)
include ht hd hs ha hp

end Forced

/-- A record reading that treats the three colours alike, for each sign and wall. -/
def ColourSymmetricReading (read : PMConstants.PacketGaugeActions.Channels → ZMod 43) : Prop :=
 ∀ (c c' : Fin 3) (s : Fin 2),read (.inl (c,s))=read (.inl (c',s)) ∧
   read (.inr (.inl (c,s)))=read (.inr (.inl (c',s)))

/-- **The parent clock reads the three colours differently.** On the channel carriers
(EP `ChannelPlacement.channelE8`) the clock reading separates every pair of colours, on
both walls and for both signs. The colour-breaking part comes from the clock plane's
second vector `cv`, which is purely internal. -/
theorem clock_reads_colours_apart : ∀ (s : Fin 2) (c c' : Fin 3),c≠c' →
 PMKAutomaton.ClockRing.clockReading (PMElementaryParticles.ChannelPlacement.channelE8 (.inl (c,s)))≠
   PMKAutomaton.ClockRing.clockReading (PMElementaryParticles.ChannelPlacement.channelE8 (.inl (c',s))) ∧
 PMKAutomaton.ClockRing.clockReading (PMElementaryParticles.ChannelPlacement.channelE8 (.inr (.inl (c,s))))≠
   PMKAutomaton.ClockRing.clockReading (PMElementaryParticles.ChannelPlacement.channelE8 (.inr (.inl (c',s)))) := by
 decide +kernel

theorem parent_clock_not_colour_symmetric :
 ¬ColourSymmetricReading (fun c => PMKAutomaton.ClockRing.clockReading (PMElementaryParticles.ChannelPlacement.channelE8 c)) := by
 intro h
 exact (clock_reads_colours_apart 0 0 1 (by decide)).1 (h 0 1 0).1

/-- **A colour record keeps its own cadence.** Colour is unbroken by the vacuum reference
(`PMConstants.ReferenceStabilizer.colour_unbroken`), so a colour record's phase reading
must treat the colours alike. The parent clock does not. So the colour record's reading
is not the parent clock's. This does not give zero time subtraction
(`own_cadence_not_zero_subtraction`). -/
theorem colour_cadence_not_parent {read : PMConstants.PacketGaugeActions.Channels → ZMod 43}
 (hsym : ColourSymmetricReading read) :
 read≠fun c => PMKAutomaton.ClockRing.clockReading (PMElementaryParticles.ChannelPlacement.channelE8 c) := by
 rintro rfl
 exact parent_clock_not_colour_symmetric hsym

/-- The parent clock's reading on the channel carriers. -/
abbrev parentReading : PMConstants.PacketGaugeActions.Channels → ZMod 43 :=
 fun c => PMKAutomaton.ClockRing.clockReading (PMElementaryParticles.ChannelPlacement.channelE8 c)

/-- [Rule 1 reading] A record subtracts one time coordinate exactly when the parent
maintains it, and the parent maintains it exactly when the record reads the parent
clock. Same pattern as the Map credit: a parent-maintained coordinate is not billed
again (`SectorMap.shared_once`, `rule1_no_double_payment`). -/
def TimeSubtractionByParent (subtracted : ℕ)
 (read : PMConstants.PacketGaugeActions.Channels → ZMod 43) : Prop :=
 subtracted=if read=parentReading then 1 else 0

/-- **A colour record subtracts no time.** Its reading is colour-symmetric, so it is
not the parent clock (`colour_cadence_not_parent`); the parent does not maintain its
time coordinate; nothing is subtracted. This is the `subtractedTime = 0` input of
`colour_configuration_D`. -/
theorem colour_zero_subtraction {read : PMConstants.PacketGaugeActions.Channels → ZMod 43}
 (hsym : ColourSymmetricReading read) {q : ℕ} (h : TimeSubtractionByParent q read) : q=0 := by
 rw [h]
 simp only [colour_cadence_not_parent hsym, ite_false]

/-- Distinct clocks are not, by themselves, a dimension-pricing contract. -/
def OwnCadence (sectorClock parentClock : ℕ → ℕ) : Prop :=
 ¬ParentClockIdentification sectorClock parentClock

/-- Configuration count read from `configDim = (D - q) + 2`, whose `+2` is the two
boundary-point coordinates: with no owned boundary that term is dropped.
The zero time subtraction must be admitted separately; clock inequality
alone does not identify it. Existing isolation ownership links stay required. -/
def ColourConfigurationIdentification (count subtractedTime : ℕ)
 (boundary : Option PMSubstrate.ImpedanceTerms.ClosedSurface) : Prop :=
 count=(Derived.configDim D subtractedTime-2)+(if boundary.isSome then 2 else 0)

theorem colour_configuration_D {count subtractedTime : ℕ}
 {boundary : Option PMSubstrate.ImpedanceTerms.ClosedSurface}
 (h : ColourConfigurationIdentification count subtractedTime boundary)
 (hb : boundary=none) (ht : subtractedTime=0) : count=D := by
 simpa [ColourConfigurationIdentification,Derived.configDim,hb,ht] using h

/-- No colour direction is supplied by the parent: its reference has no colour
response (PMConstants `ReferenceStabilizer.colour_unbroken`) and its clock is not
usable by a colour record (`colour_cadence_not_parent`). This does not yet construct
the physical independent-axis readout. -/
def UnanchoredColourFrame (parent : Finset (Fin D)) : Prop := parent=∅

theorem own_cadence_not_zero_subtraction :
 OwnCadence (fun n => 2*n) id ∧ Derived.configDim D 1-2=D-1 ∧ Derived.configDim D 1-2≠D := by
 refine ⟨?_,by simp [Derived.configDim],?_⟩
 · intro h
   have he := congrFun h 1
   norm_num at he
 · norm_num [Derived.configDim,D_eq]

/-- A supplied fully regulated unanchored D-axis frame has D TOTAL labels.
Its physical frame/readout and all-axis displacement admission are not
consequences of RM or of clock inequality. -/
theorem colour_total_count (regulated : ℕ → Finset (Fin D))
 (h : ∀ n,(univ : Finset (Fin D))⊆regulated n) (n : ℕ) : (regulated n).card=D := by
 have he : regulated n=univ := eq_univ_of_forall (fun x => h n (mem_univ x))
 rw [he,card_univ,Fintype.card_fin]

end PMFermionConstants.RegulationForcing
