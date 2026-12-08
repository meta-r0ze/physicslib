import PMKAutomaton.RecordLabels
import PMKAutomaton.SectorPillars
import PMElementaryParticles.CatalogueSelection

/-!
# Catalogue channels as records, and Q/B/L at the vertices

**Channels to records.** A catalogue channel names an internal carrier (axis and sign,
`PMKAutomaton.SectorPillars.carrier`) on one wall. A massive fermion is one record spanning its left
and right channel, which share the carrier (KA `RecordLabels`, `moving_on_sites`, `hop_electric`), so
the record's internal label is the channel's carrier (`channelCarrier`).

* `channel_charge`: the record's internal charge is the catalogue's electric label, for all 16
  channels.
* `channel_record`: every catalogue entry `(g, channel)` is a labelled record at rest: an eigenmode
  of the record update with the record's phase, carrying the catalogue's electric charge.

**Q/B/L at the vertices.** The record update keeps charge and species (`RecordLabels.charge_conserved`,
`species_conserved`). At a vertex the labels of the final records and the emitted boson sum to the
initial record's (`CatalogueSelection.Allowed`):

* `weak_vertex_allowed`: a weak step (`flipWeak`) with one charged W;
* `colour_vertex_allowed`: a colour step (`permuteColour`) with a gluon;
* `scalar_vertex_allowed`: the mass link, from a left channel to the right channel with the same
  carrier, with the scalar (`Catalogue.Scalar`).

Not covered: a nonzero vertex amplitude, and the conjugation label. `ProtocolDynamics.State` has no
conjugation flag; the catalogue carries it (`SignedMatter`), and its record side is open (TODO).
-/

noncomputable section
namespace PMElementaryParticles.CatalogueRecords
open Matrix PMConstants PMConstants.PacketGaugeActions Catalogue CatalogueSelection
open PMKAutomaton.TypedModes
open scoped Kronecker

/-- The record label of a catalogue channel: its internal carrier. -/
abbrev channelCarrier (ch : Channels) : InternalCarrier 0 := PMKAutomaton.SectorPillars.carrier ch

/-- **The record's charge is the catalogue's electric label.** -/
theorem channel_charge : ∀ ch : Channels,
    PMKAutomaton.TypedModes.electric 0 (channelCarrier ch) = CarrierChannels.electric ch := by
  decide +kernel

/-- **Every catalogue entry is a labelled record at rest**, with the catalogue's charge. -/
theorem channel_record (g : PMSubstrate.Generation) (ch : Channels) (d τ : ℝ) :
    liftInternal 0 (PMAction.Execution.ModeRecord.modeUpdate
        (PMAction.ReferenceDetuning.Hw d 0 ⊗ₖ
          (1 : Matrix PMSubstrate.Generation PMSubstrate.Generation ℂ)) τ) *ᵥ
        tensor (tensor (PMAction.Execution.RestProtocol.restMode d) (Pi.single g 1))
          (Pi.single (channelCarrier ch) 1) =
      Complex.exp (((-(PMAction.Execution.RestProtocol.restEnergy d * τ) : ℝ) : ℂ) * Complex.I) •
        tensor (tensor (PMAction.Execution.RestProtocol.restMode d) (Pi.single g 1))
          (Pi.single (channelCarrier ch) 1) ∧
    ((1 : Matrix External External ℂ) ⊗ₖ chargeOperator 0) *ᵥ
        tensor (tensor (PMAction.Execution.RestProtocol.restMode d) (Pi.single g 1))
          (Pi.single (channelCarrier ch) 1) =
      (CarrierChannels.electric ch : ℂ) •
        tensor (tensor (PMAction.Execution.RestProtocol.restMode d) (Pi.single g 1))
          (Pi.single (channelCarrier ch) 1) := by
  obtain ⟨h1, h2⟩ := PMKAutomaton.RecordLabels.rest_record_labels 0
    (species 0 (channelCarrier ch)) d τ g (channelCarrier ch) rfl
  refine ⟨h1, ?_⟩
  rw [h2, ← charge_of_type 0 _ (channelCarrier ch) rfl, channel_charge]

/-! ## Vertices -/

/-- **A weak step conserves Q/B/L with one charged W.** -/
theorem weak_vertex_allowed : ∀ (b : Bool) (g : PMSubstrate.Generation) (c : Channels),
    flipWeak c ≠ c →
      ∃ s : Fin 2, Allowed (.inl (b, g, c)) [.inl (b, g, flipWeak c), .inr (.inl (.inr (.inl s)))] := by
  decide +kernel

/-- **A colour step conserves Q/B/L with a gluon.** -/
theorem colour_vertex_allowed : ∀ (b : Bool) (g : PMSubstrate.Generation) (c : Channels) (a a' : Fin 3),
    Allowed (.inl (b, g, c)) [.inl (b, g, permuteColour a a' c), .inr (.inl (.inr (.inr (.inr 0))))] := by
  decide +kernel

/-- **The mass link conserves Q/B/L with the scalar**: from a left channel to the right channel with
the same carrier (the same axis and sign, `SectorPillars.carrier_readout`). -/
theorem scalar_vertex_allowed : ∀ (b : Bool) (g : PMSubstrate.Generation) (c : Channels),
    CarrierChannels.wall c = true →
      ∃ c' : Channels, CarrierChannels.wall c' = false ∧ CarrierChannels.axis c' = CarrierChannels.axis c ∧
        CarrierChannels.positiveSign c' = CarrierChannels.positiveSign c ∧
        Allowed (.inl (b, g, c)) [.inl (b, g, c'), .inr (.inr ())] := by
  decide +kernel

end PMElementaryParticles.CatalogueRecords
