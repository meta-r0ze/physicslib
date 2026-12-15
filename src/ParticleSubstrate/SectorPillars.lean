import ParticleSubstrate.TypedModes
import ParticleSubstrate.LineCount
import E8Constants.ProgramClasses
import E8Transfer.NodeElimination
import PersistenceMechanics.PillarNecessity

/-!
# Typed sector screens and named physical survival inputs

A candidate has one of the existing 16 channel labels, a nonzero generation
key and an independent outer-wall label: 96 labels. Colour multiplicities
are already in those 16 channels. A spin polarization doubles this to the
192 basis states of TypedModes.Mode 0. Doubling a physical survivor count
would additionally require SpinBlindAdmission. The channel's left/right role supplies
a chirality label; it is not identified with the independent outer wall.
The explicit embedding uses internal carrier axes and spacetime Sites separately.

The principal-line capacity and fixed Wilson corner gap are proved objects.
Gauge Map uses exactly the weak, colour and hypercharge tests of the canonical
E8Constants.ProgramClasses. It removes the total GAUGE singlet under those
tests, not every state indistinguishable from an unspecified physical reference.
The optional vacuum-lock screen is precisely the existing zero-momentum
Hamiltonian kernel. Identifying it with a physical sector's coherence is a
named premise; a general coin is not restricted to that kernel here.

The survival screen that stored supplied pillar predicates per label (`Hypotheses`, `Survives`,
`RealizesGeneric`) is retired: a record's six pillars are theorems of its execution (E8Action
`Execution`: `ModeRecord.modeRecord_six_pillars`; ParticleConstants `RowRecord.electron_record_six_pillars`, the
muon and tau composites), isolated colour fails by ParticleAction `ColourConfinement.isolated_colour_records`,
and what a tick counts is `PersistenceMechanics.TickRegistration`. What remains here are the label
facts: the 96 candidates, their carriers and embedding, and the gauge-Map screen (90 labels; 45
with the vacuum lock).
The rest line hamiltonian 0 δ is the aligned-root line at rest (`RootFermion.root_rest`).
-/
noncomputable section
namespace ParticleSubstrate.SectorPillars
open Matrix E8Action E8Constants

structure Candidate where
 channel : PacketGaugeActions.Channels
 key : E8Substrate.Generation
 outerWall : Bool
 deriving DecidableEq,Fintype

/-- An actual minimal internal vector with the channel's axis and sign. -/
def carrierBox (c : PacketGaugeActions.Channels) : CarrierEvents.Box :=
 fun i => if i=CarrierChannels.axis c then (if CarrierChannels.positiveSign c then 4 else 0) else 2

theorem carrierBox_valid : ∀ c,CarrierEvents.valid 0 (carrierBox c) := by decide +kernel

def carrier (c : PacketGaugeActions.Channels) : TypedModes.InternalCarrier 0 :=
 ⟨carrierBox c,carrierBox_valid c⟩

theorem carrier_readout : ∀ c,
 CarrierChannels.carrierAxis (carrier c)=CarrierChannels.axis c ∧
 CarrierRepresentation.positive (carrier c)=CarrierChannels.positiveSign c := by decide +kernel

def component (negative : Bool) (spin : Fin 2) : Fin 4 :=
 if negative then ⟨spin.val+2,by omega⟩ else ⟨spin.val,by omega⟩

/-- Outer wall, gamma chirality, and spin. The reference wall is inr. -/
def site (p : Bool × Bool × Fin 2) : ConcreteFermion.Sites :=
 if p.1 then .inr (component p.2.1 p.2.2) else .inl (component p.2.1 p.2.2)

theorem site_injective : Function.Injective site := by decide +kernel

def embedding (p : Candidate × Fin 2) : TypedModes.Mode 0 :=
 ((site (p.1.outerWall,CarrierChannels.wall p.1.channel,p.2),p.1.key),carrier p.1.channel)

theorem embedding_injective : Function.Injective embedding := by
 rintro ⟨⟨c,k,w⟩,s⟩ ⟨⟨d,l,v⟩,t⟩ h
 have hs := site_injective (congrArg (fun p : TypedModes.Mode 0 => p.1.1) h)
 have hw := congrArg Prod.fst hs
 have hr := congrArg (fun p : Bool × Bool × Fin 2 => p.2.1) hs
 have hspin := congrArg (fun p : Bool × Bool × Fin 2 => p.2.2) hs
 have hk := congrArg (fun p : TypedModes.Mode 0 => p.1.2) h
 have hv : carrier c=carrier d := congrArg Prod.snd h
 have hc : c=d := CarrierChannels.channel_unique c d hr
   (by rw [←(carrier_readout c).1,←(carrier_readout d).1,hv])
   (by rw [←(carrier_readout c).2,←(carrier_readout d).2,hv])
 cases hc;cases hw;cases hk;cases hspin;rfl

theorem candidate_counts : Fintype.card Candidate=96 ∧
 Fintype.card (Candidate × Fin 2)=Fintype.card (TypedModes.Mode 0) := by
 constructor
 · decide +kernel
 · rw [TypedModes.mode_card]
   decide +kernel

/-- The enumeration covers the entire typed carrier basis, with spin
polarization restored. It is a basis equivalence, not physical admission. -/
def basisEquiv : (Candidate × Fin 2) ≃ TypedModes.Mode 0 :=
 Equiv.ofBijective embedding (by
  classical
  refine ⟨embedding_injective,?_⟩
  by_contra hn
  have ht := Fintype.card_lt_of_injective_not_surjective embedding embedding_injective hn
  have he := candidate_counts.2
  omega)

/-- Internal triality frames do not add another generation multiplicity. -/
def carrierFrame (c : Fin 3) : TypedModes.Mode c ≃ TypedModes.Mode 0 :=
 Equiv.prodCongr (Equiv.refl _) (SectorCharge.toVector c)

/-- The literal packet type agrees with TypedModes' outer-wall readout on
the locked subspace. Away from it, physical readout admission is not inferred. -/
theorem locked_type_agreement : ∀ (c : PacketGaugeActions.Channels) (w : Bool) (spin : Fin 2),
 w=CarrierChannels.wall c →
 TypedModes.wallType 0 (site (w,CarrierChannels.wall c,spin),carrier c)=
 RequirementTable.ty (PacketGaugeActions.channelIndex c) := by decide +kernel

/-- The declared gauge-observable Map. Other physical probes need admission. -/
def Map (p : Candidate) : Prop := ProgramClasses.classOf p.channel≠4
instance (p : Candidate) : Decidable (Map p) := inferInstanceAs (Decidable (_≠_))

theorem map_observable_iff (p : Candidate) : Map p ↔
 ¬(ProgramClasses.Unmoved p.channel ∧ CarrierChannels.hyper p.channel=0) := by
 rw [ProgramClasses.invisible_iff]
 rfl

/-- Algebraic vacuum-lock screen, not an imposed physical-coin law. -/
def Locked (p : Candidate) : Prop := p.outerWall=CarrierChannels.wall p.channel
instance (p : Candidate) : Decidable (Locked p) := inferInstanceAs (Decidable (_=_))

theorem lock_is_kernel (w role : Bool) (spin : Fin 2) :
 ConcreteFermion.hamiltonian 0 0*ᵥ Pi.single (site (w,role,spin)) (1:ℂ)=0 ↔ w=role := by
 rw [ConcreteFermion.kernel_coordinates]
 cases w <;> cases role <;> fin_cases spin <;> norm_num [site,component,Pi.single_apply]

def Coloured (p : Candidate) : Prop := CarrierChannels.axis p.channel≠0
instance (p : Candidate) : Decidable (Coloured p) := inferInstanceAs (Decidable (_≠_))

def mapScreen : Finset Candidate := Finset.univ.filter Map
def lockedScreen : Finset Candidate := mapScreen.filter Locked

theorem screen_counts : mapScreen.card=90 ∧ lockedScreen.card=45 ∧
 (mapScreen.filter Coloured).card=72 ∧ (lockedScreen.filter Coloured).card=36 := by decide +kernel

theorem map_removes_exactly_singlet (p : Candidate) :
 p∉mapScreen ↔ ProgramClasses.classOf p.channel=4 := by simp [mapScreen,Map]

theorem total_singlet_iff (p : Candidate) : ¬Map p ↔
 p.channel=Sum.inr (Sum.inr (Sum.inr (0 : Fin 2))) := by
 simp only [Map,not_not]
 generalize p.channel=c
 revert c
 decide +kernel

theorem class_counts : ∀ c : Fin 6,
 (lockedScreen.filter fun p => ProgramClasses.classOf p.channel=c).card=
 (![18,9,9,6,0,3] : Fin 6 → ℕ) c := by decide +kernel

theorem generation_counts : ∀ g : E8Substrate.Generation,
 (mapScreen.filter fun p => p.key=g).card=30 ∧
 (lockedScreen.filter fun p => p.key=g).card=15 ∧
 (lockedScreen.filter fun p => p.key=g ∧ Coloured p).card=12 := by decide +kernel

theorem coloured_map : ∀ p : Candidate,Coloured p → Map p := by decide +kernel

/-- The declared gauge tests do not exhaust the typed state labels: two
external wall components can have the same invisible gauge channel. Physical
reference/readout admission is therefore separate from this Map screen. -/
theorem singlet_components_distinct (g : E8Substrate.Generation) :
 let c : PacketGaugeActions.Channels := .inr (.inr (.inr 0))
 let p : Candidate := ⟨c,g,false⟩
 let q : Candidate := ⟨c,g,true⟩
 ¬Map p ∧ ¬Map q ∧ embedding (p,0)≠embedding (q,0) := by
 dsimp
 refine ⟨by simp [Map,ProgramClasses.classOf],by simp [Map,ProgramClasses.classOf],?_⟩
 intro h
 have he := embedding_injective h
 have hb := congrArg (fun p : Candidate × Fin 2 => p.1.outerWall) he
 exact Bool.false_ne_true hb

end ParticleSubstrate.SectorPillars
