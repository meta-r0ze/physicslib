import PMKAutomaton.TypedModes
import PMKAutomaton.LineCount
import PMConstants.ProgramClasses
import PMAction.NodeElimination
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
PMConstants.ProgramClasses. It removes the total GAUGE singlet under those
tests, not every state indistinguishable from an unspecified physical reference.
The optional vacuum-lock screen is precisely the existing zero-momentum
Hamiltonian kernel. Identifying it with a physical sector's coherence is a
named premise; a general coin is not restricted to that kernel here.

Positive distance to the admitted non-viable set, a physical record/reference
readout, node-leg prices (not amplitudes), actual coin coherence and recurring
cycles are not selected by the label tree. Hypotheses stores the missing
survival predicates without inventing their mechanisms. The adapters state
what metric Margin and a uniform transition Toll would mean. NodeElimination's
leg identities alone do not price those transitions. Nor do these labels
identify the generic PillarNecessity dynamics or its disturbance class.

Consequently the complete survivor count is NOT forced: formal completions
range from zero to the 90 gauge-visible labels. With the additional vacuum-lock
identification, the upper screen has 45 labels, including 36 colour components.
These are conditional label counts, not admitted isolated particles. No
confinement theorem or pillar prices are inferred. Stage-two pillar counts
must come from executions; OccupancyCost.countable_costs_at_residual prevents
a fixed-residual integer ledger from representing every arbitrary real price.
-/
noncomputable section
namespace PMKAutomaton.SectorPillars
open Matrix PMAction PMConstants

structure Candidate where
 channel : PacketGaugeActions.Channels
 key : PMSubstrate.Generation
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

theorem generation_counts : ∀ g : PMSubstrate.Generation,
 (mapScreen.filter fun p => p.key=g).card=30 ∧
 (lockedScreen.filter fun p => p.key=g).card=15 ∧
 (lockedScreen.filter fun p => p.key=g ∧ Coloured p).card=12 := by decide +kernel

theorem coloured_map : ∀ p : Candidate,Coloured p → Map p := by decide +kernel

/-- The declared gauge tests do not exhaust the typed state labels: two
external wall components can have the same invisible gauge channel. Physical
reference/readout admission is therefore separate from this Map screen. -/
theorem singlet_components_distinct (g : PMSubstrate.Generation) :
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

/-- Named inputs, not a list of invented physical mechanisms. -/
structure Hypotheses where
 phase : Candidate → ℂ
 positiveMargin : Candidate → Prop
 coherent : Candidate → Prop
 positiveLegPrice : Candidate → Prop
 recurringCycle : Candidate → Prop

/-- Metric Margin once a physical state and viable set have been supplied. -/
def MetricMargin (V : Set (TypedModes.State 0)) (psi : TypedModes.State 0) : Prop :=
 0<Metric.infDist psi Vᶜ

/-- An operational Toll once actual leg-event durations have been supplied.
NodeElimination gives amplitudes, not this uniform time-cost floor. -/
def LegToll (duration : ℕ → ℝ) : Prop := ∃ c>0,∀ n,c≤duration n

/-- An admitted physical record/readout must justify using only these
internal gauge tests to represent distinguishability from its reference. -/
def GaugeMapAdmission (readable : Candidate → Prop) : Prop := ∀ p,readable p ↔ Map p

/-- Physical viable-set identification, not supplied by a spectral gap. -/
def MarginAdmission (h : Hypotheses) (V : Set (TypedModes.State 0))
 (state : Candidate → TypedModes.State 0) : Prop :=
 ∀ p,h.positiveMargin p ↔ MetricMargin V (state p)

/-- Physical node-leg price/time identification; amplitude is not a price. -/
def NodeLegPriceAdmission (h : Hypotheses) (duration : Candidate → ℕ → ℝ) : Prop :=
 ∀ p,h.positiveLegPrice p ↔ LegToll (duration p)

def Capacity (h : Hypotheses) (p : Candidate) : Prop :=
 43*AlignedRestPhase.eigenphase (h.phase p)≤PMSubstrate.capacityTerm PMSubstrate.baseline

def Margin (h : Hypotheses) (p : Candidate) := h.positiveMargin p
def Protocol (h : Hypotheses) (p : Candidate) := h.coherent p
def Toll (h : Hypotheses) (p : Candidate) := h.positiveLegPrice p
def Governor (h : Hypotheses) (p : Candidate) :=
 GenerationIndex.CornersGapped FixedWalk.fixedRates ∧ h.recurringCycle p

def Survives (h : Hypotheses) (p : Candidate) : Prop :=
 Capacity h p ∧ Margin h p ∧ Map p ∧ Protocol h p ∧ Toll h p ∧ Governor h p

/-- Six application bridges still owed before generic persistence implies
these sector screens. No physical instance is asserted. -/
structure RealizesGeneric {E : Type*} [NormedAddCommGroup E]
 {P : Type*} [PersistenceMechanics.PillarNecessity.ProtocolReading P]
 (h : Hypotheses) (p : Candidate) (m : PersistenceMechanics.PillarNecessity.Model E P) : Prop where
 capacity : PersistenceMechanics.PillarNecessity.Capacity m → Capacity h p
 margin : PersistenceMechanics.PillarNecessity.Margin m → Margin h p
 map : PersistenceMechanics.PillarNecessity.Map m → Map p
 protocol : PersistenceMechanics.PillarNecessity.Protocol m → Protocol h p
 toll : PersistenceMechanics.PillarNecessity.Toll m → Toll h p
 governor : PersistenceMechanics.PillarNecessity.Governor m → Governor h p

theorem sector_necessary {E : Type*} [NormedAddCommGroup E]
 {P : Type*} [PersistenceMechanics.PillarNecessity.ProtocolReading P]
 (h : Hypotheses) (p : Candidate) (m : PersistenceMechanics.PillarNecessity.Model E P)
 (bridge : RealizesGeneric h p m) (hp : PersistenceMechanics.PillarNecessity.Persists m) :
 Survives h p := by
 obtain ⟨hc,hm,hmap,hp,ht,hg⟩ := PersistenceMechanics.PillarNecessity.six_necessary m hp
 exact ⟨bridge.capacity hc,bridge.margin hm,bridge.map hmap,bridge.protocol hp,
  bridge.toll ht,bridge.governor hg⟩

def survivors (h : Hypotheses) : Finset Candidate := by
 classical
 exact Finset.univ.filter (Survives h)

/-- A physical full-basis survival predicate needs this identification
before its label count can be doubled by spin polarization. -/
def SpinBlindAdmission (h : Hypotheses) (full : Candidate × Fin 2 → Prop) : Prop :=
 ∀ p spin,full (p,spin) ↔ Survives h p

theorem survives_iff (h : Hypotheses) (p : Candidate) : Survives h p ↔
 Map p ∧ h.positiveMargin p ∧ h.coherent p ∧ h.positiveLegPrice p ∧ h.recurringCycle p := by
 have hc : Capacity h p := AlignedRestPhase.line_phase_bound _
 have hg := FixedWalk.fixed_doublers_gapped
 simp only [Survives,Margin,Protocol,Toll,Governor,hc,hg,true_and]
 tauto

theorem mem_survivors (h : Hypotheses) (p : Candidate) : p∈survivors h ↔ Survives h p := by
 classical
 simp only [survivors,Finset.mem_filter,Finset.mem_univ,true_and]

theorem survivors_subset (h : Hypotheses) : survivors h⊆mapScreen := by
 intro p hp
 have hs : Survives h p := (mem_survivors h p).mp hp
 simpa [mapScreen] using ((survives_iff h p).mp hs).1

/-- Logical completion for an underdetermination witness, not admission of
any physical margin, leg law, recurrence or coin. The phase remains arbitrary. -/
def openCompletion (phase : Candidate → ℂ) : Hypotheses :=
 ⟨phase,fun _ => True,fun _ => True,fun _ => True,fun _ => True⟩
def rejectedCompletion (phase : Candidate → ℂ) : Hypotheses :=
 ⟨phase,fun _ => False,fun _ => True,fun _ => True,fun _ => True⟩
def lockedCompletion (phase : Candidate → ℂ) : Hypotheses :=
 ⟨phase,fun _ => True,Locked,fun _ => True,fun _ => True⟩

theorem completion_sets (phase : Candidate → ℂ) :
 survivors (openCompletion phase)=mapScreen ∧
 survivors (rejectedCompletion phase)=∅ ∧
 survivors (lockedCompletion phase)=lockedScreen := by
 classical
 constructor
 · ext p;rw [mem_survivors,survives_iff];simp [openCompletion,mapScreen]
 · constructor
   · ext p;rw [mem_survivors,survives_iff];simp [rejectedCompletion]
   · ext p;rw [mem_survivors,survives_iff];simp [lockedCompletion,lockedScreen,mapScreen,and_comm]

theorem count_not_forced (phase : Candidate → ℂ) :
 (survivors (openCompletion phase)).card=90 ∧
 (survivors (rejectedCompletion phase)).card=0 ∧
 (survivors (lockedCompletion phase)).card=45 := by
 rw [(completion_sets phase).1,(completion_sets phase).2.1,(completion_sets phase).2.2]
 exact ⟨screen_counts.1,by simp,screen_counts.2.1⟩

/-- The additional physical protocol-to-vacuum-kernel identification. -/
def VacuumProtocolAdmission (h : Hypotheses) : Prop := ∀ p,h.coherent p ↔ Locked p

theorem survivor_upper_bound (h : Hypotheses) : (survivors h).card≤90 :=
 (Finset.card_le_card (survivors_subset h)).trans_eq screen_counts.1

theorem locked_upper_bound (h : Hypotheses) (hlock : VacuumProtocolAdmission h) :
 (survivors h).card≤45 := by
 have hs : survivors h⊆lockedScreen := by
  intro p hp
  have hv := (survives_iff h p).mp ((mem_survivors h p).mp hp)
  exact Finset.mem_filter.mpr ⟨survivors_subset h hp,(hlock p).mp hv.2.2.1⟩
 exact (Finset.card_le_card hs).trans_eq screen_counts.2.1

/-- Conditional exact count for an actual supplied predicate profile.
None of these physical admission hypotheses is selected by the label tree. -/
theorem admitted_locked_count (h : Hypotheses) (hp : VacuumProtocolAdmission h)
 (hm : ∀ p,h.positiveMargin p) (ht : ∀ p,h.positiveLegPrice p)
 (hg : ∀ p,h.recurringCycle p) : (survivors h).card=45 := by
 have he : survivors h=lockedScreen := by
  ext p
  rw [mem_survivors,survives_iff]
  simp [lockedScreen,mapScreen,hm p,ht p,hg p,hp p,and_comm]
 rw [he]
 exact screen_counts.2.1

/-- Colour is already in the channel multiplicities. Even the locked
screen retains every Q colour component at every key. No isolation test occurs. -/
theorem coloured_survives_completion (phase : Candidate → ℂ)
 (g : PMSubstrate.Generation) (colour : Fin 3) (sign : Fin 2) :
 let p : Candidate := ⟨.inl (colour,sign),g,true⟩
 Coloured p ∧ p∈survivors (lockedCompletion phase) := by
 dsimp
 rw [(completion_sets phase).2.2]
 simp [Coloured,lockedScreen,mapScreen,Map,Locked,ProgramClasses.classOf,CarrierChannels.wall,CarrierChannels.axis]

/-- With gauge Map and the common geometric bounds satisfied, exclusion
must come from one of the four still-free physical predicates. -/
theorem exclusion_needs_physical_input (h : Hypotheses) (p : Candidate)
 (hm : Map p) (hn : ¬Survives h p) :
 ¬h.positiveMargin p ∨ ¬h.coherent p ∨ ¬h.positiveLegPrice p ∨ ¬h.recurringCycle p := by
 classical
 rw [survives_iff] at hn
 tauto

theorem coloured_exclusion_needs_input (h : Hypotheses) (p : Candidate)
 (hc : Coloured p) (hn : ¬Survives h p) :
 ¬h.positiveMargin p ∨ ¬h.coherent p ∨ ¬h.positiveLegPrice p ∨ ¬h.recurringCycle p :=
 exclusion_needs_physical_input h p (coloured_map p hc) hn

end PMKAutomaton.SectorPillars
