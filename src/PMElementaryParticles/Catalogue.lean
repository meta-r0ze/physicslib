import PMConstants.ProgramClasses
import PMElementaryParticles.ClockWalk
import PMConstants.CarrierChannels
import PMElementaryParticles.WalkSpinTransport
import PMConstants.BaryonNumber
import PMConstants.RequirementTable
import PMConstants.ReferenceMasses

/-!
# Finite catalogue of the supplied carrier representation

This inventory is conditional on SCOPE's carrier and representation-content
premises. It does not classify all representations allowed by the symmetries.
Continuous internal groups admit other representations. Sixteen counts chiral
channel components, not sixteen Dirac particles, spin states or antiparticles.
There are three generation keys. Their identification with ordered observed
families is a comparison convention, not a mass theorem.

Antiparticles are the conjugate label inventory. Gauge entries are generator
components: two neutral electroweak directions, two charged directions and
colour directions. Their polarizations and spin are in `GaugeModes`. The scalar
entry is the reference doublet's radial direction, the one direction no generator
moves (`GaugeModes.scalar_mode_count`): neutral, colour singlet, integral parity. Map removes
only the invisible MATTER channel under ProgramClasses' stated observables.
The isolated-colour filter is conditional: ring Margin is not a confinement
proof. Passing this filter is not a recurrence certificate.

The certified spin module supplies half-integral central-rotation parity;
the vector action supplies integral parity. These are not by themselves a
continuous-spin magnitude, a helicity theorem or a full little-group character
table. CatalogueSpin records the representation results used by this column.
-/
noncomputable section
namespace PMElementaryParticles.Catalogue
open Matrix PMConstants PMConstants.PacketGaugeActions

abbrev Matter := PMSubstrate.Generation × Channels
abbrev SignedMatter := Bool × Matter

/-- Six off-diagonal colour matrix coordinates; diagonal traceless coordinates follow separately. -/
abbrev ColourOffDiagonal := {p : Fin 3 × Fin 3 // p.1 ≠ p.2}
abbrev ColourDirection := ColourOffDiagonal ⊕ Fin 2
/-- Neutral directions (photon/Z comparison names), W pair, and colour adjoint. -/
abbrev Gauge := Fin 2 ⊕ (Fin 2 ⊕ ColourDirection)
/-- The scalar: the doublet's radial direction (`GaugeModes.doublet_decomposition`). -/
abbrev Scalar := Unit
abbrev Boson := Gauge ⊕ Scalar
abbrev Object := SignedMatter ⊕ Boson

inductive ColourRep | singlet | fundamental | conjugateFundamental | adjoint
  deriving DecidableEq, Repr
/-- `radial`: the doublet's radial direction, fixed by the unbroken charge and moved by no
generator (`GaugeModes.tangent_not_radial`). -/
inductive WeakRep | singlet | doublet | adjointComponent | neutralMixture | radial
  deriving DecidableEq, Repr
inductive RotationParity | integral | halfIntegral
  deriving DecidableEq, Repr

structure AdditiveLabels where
  electric : ℚ
  baryon : ℚ
  lepton : ℚ
  deriving DecidableEq, Repr

def conjugateLabels (a : AdditiveLabels) : AdditiveLabels :=
  ⟨-a.electric,-a.baryon,-a.lepton⟩

def channelLabels (c : Channels) : AdditiveLabels :=
  ⟨PMConstants.CarrierChannels.electric c,BaryonNumber.baryon c,BaryonNumber.lepton c⟩

def matterLabels (m : SignedMatter) : AdditiveLabels :=
  if m.1 then conjugateLabels (channelLabels m.2.2) else channelLabels m.2.2

/-- Gauge charge is the difference of the carried doublet charges, not an independent table. -/
def gaugeLabels : Gauge → AdditiveLabels
  | .inl _ => ⟨0,0,0⟩
  | .inr (.inl s) =>
      let d := PMConstants.CarrierChannels.electric (.inr (.inr (.inl 0))) -
        PMConstants.CarrierChannels.electric (.inr (.inr (.inl 1)))
      ⟨if s=0 then d else -d,0,0⟩
  | .inr (.inr _) => ⟨0,0,0⟩

/-- The scalar is the reference's own (neutral) direction: no additive charge. -/
def bosonLabels : Boson → AdditiveLabels
  | .inl g => gaugeLabels g
  | .inr _ => ⟨0,0,0⟩

def labels : Object → AdditiveLabels := Sum.elim matterLabels bosonLabels

def weakRep (c : Channels) : WeakRep :=
  if RequirementTable.isoDim (RequirementTable.ty (channelIndex c))=2 then .doublet else .singlet

def colourRep : Object → ColourRep
  | .inl m => if RequirementTable.colourDim (RequirementTable.ty (channelIndex m.2.2))=1 then .singlet
      else if m.1 then .conjugateFundamental else .fundamental
  | .inr (.inl (.inr (.inr _))) => .adjoint
  | .inr _ => .singlet

/-- After the reference restriction, neutral electroweak directions are mixtures, not extra doublets. -/
def weakContent : Object → WeakRep
  | .inl m => weakRep m.2.2
  | .inr (.inl (.inl _)) => .neutralMixture
  | .inr (.inl (.inr (.inl _))) => .adjointComponent
  | .inr (.inl (.inr (.inr _))) => .singlet
  | .inr (.inr _) => .radial

def generation : Object → Option PMSubstrate.Generation
  | .inl m => some m.2.1
  | .inr _ => none

def rotationParity : Object → RotationParity
  | .inl _ => .halfIntegral
  | .inr _ => .integral

theorem channels_per_generation : Fintype.card Channels=16 := by decide +kernel
theorem generations : Fintype.card PMSubstrate.Generation=3 := PMSubstrate.Generation.card
theorem matter_count : Fintype.card Matter=48 := by decide +kernel
theorem signed_matter_count : Fintype.card SignedMatter=96 := by decide +kernel

theorem colour_off_diagonal_count : Fintype.card ColourOffDiagonal=6 := by decide +kernel
theorem colour_direction_count : Fintype.card ColourDirection=8 := by decide +kernel
theorem gauge_count : Fintype.card Gauge=12 := by decide +kernel
theorem boson_count : Fintype.card Boson=13 := by decide +kernel
theorem object_count : Fintype.card Object=109 := by decide +kernel

/-- The six representation multiplicities of the selected sixteen-channel inventory. -/
theorem class_counts :
    (Finset.univ.filter fun c : Channels => PMConstants.ProgramClasses.classOf c=0).card=6 ∧
    (Finset.univ.filter fun c : Channels => PMConstants.ProgramClasses.classOf c=1).card=3 ∧
    (Finset.univ.filter fun c : Channels => PMConstants.ProgramClasses.classOf c=2).card=3 ∧
    (Finset.univ.filter fun c : Channels => PMConstants.ProgramClasses.classOf c=3).card=2 ∧
    (Finset.univ.filter fun c : Channels => PMConstants.ProgramClasses.classOf c=4).card=1 ∧
    (Finset.univ.filter fun c : Channels => PMConstants.ProgramClasses.classOf c=5).card=1 := by decide +kernel

theorem channel_axes_agree : ∀ c, BaryonNumber.axisOf c=PMConstants.CarrierChannels.axis c := by decide +kernel

theorem colour_from_axis : ∀ c : Channels,
    RequirementTable.colourDim (RequirementTable.ty (channelIndex c))=
      if PMConstants.CarrierChannels.axis c=0 then 1 else 3 := by decide +kernel

theorem weak_from_wall : ∀ c : Channels,
    RequirementTable.isoDim (RequirementTable.ty (channelIndex c))=
      if PMConstants.CarrierChannels.wall c then 2 else 1 := by decide +kernel

theorem charged_gauge_labels :
    (gaugeLabels (.inr (.inl 0))).electric=1 ∧
      (gaugeLabels (.inr (.inl 1))).electric= -1 := by decide +kernel

def mapReadable : Object → Prop
  | .inl m => PMConstants.ProgramClasses.classOf m.2.2 ≠ 4
  | .inr _ => True
instance (o : Object) : Decidable (mapReadable o) := by cases o <;> unfold mapReadable <;> infer_instance

def colourSinglet (o : Object) : Prop := colourRep o=.singlet
instance (o : Object) : Decidable (colourSinglet o) := inferInstanceAs (Decidable (colourRep o=.singlet))

def visible : Finset Object := Finset.univ.filter mapReadable
def isolatedCandidates : Finset Object := visible.filter colourSinglet

theorem map_matter_iff (m : SignedMatter) : mapReadable (.inl m) ↔ PMConstants.ProgramClasses.classOf m.2.2 ≠ 4 := Iff.rfl

theorem map_observable_iff (m : SignedMatter) : mapReadable (.inl m) ↔
    ¬ (PMConstants.ProgramClasses.Unmoved m.2.2 ∧ PMConstants.CarrierChannels.hyper m.2.2=0) := by
  simp only [mapReadable,PMConstants.ProgramClasses.invisible_iff]

theorem visible_matter_count :
    (Finset.univ.filter fun m : Matter => PMConstants.ProgramClasses.classOf m.2 ≠ 4).card=45 := by decide +kernel

theorem visible_signed_count : (visible.filter fun o => o.isLeft=true).card=90 := by decide +kernel

/-- These are conditional candidate counts, not a proof of isolated recurrence. -/
theorem isolated_counts :
    (isolatedCandidates.filter fun o => o.isLeft=true).card=18 ∧
      (isolatedCandidates.filter fun o => o.isRight=true).card=5 := by decide +kernel

theorem isolated_total : isolatedCandidates.card=23 := by decide +kernel

/-- Every persisting object is a colour singlet. A property of a persistence predicate; for the
catalogue's persistence it is a theorem (`ColourConfinement.isolated_colour_records`). -/
def IsolatedColour (persists : Object → Prop) : Prop :=
  ∀ o, persists o → colourSinglet o

theorem persistent_subset (persists : Object → Prop)
    (hMap : ∀ o, persists o → mapReadable o) (hColour : IsolatedColour persists) :
    ∀ o, persists o → o ∈ isolatedCandidates := by
  intro o ho
  simp only [isolatedCandidates,visible,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨hMap o ho,hColour o ho⟩

/-- This parity statement belongs to the declared spin fibre, not to an unproved particle identification. -/
theorem matter_rotation (_m : SignedMatter) (v : Fin 4 → ℂ) :
    PMKAutomaton.AlignedSpinLift.wordMatrix [0,2,0,2]*ᵥv= -v := by
  rw [WalkSpinTransport.spin_rotation_word]
  simp only [neg_mulVec,one_mulVec]

/-- Gauge vector components have integral parity under the same certified vector rotation. -/
theorem gauge_rotation (_b : Gauge) (z : PMKAutomaton.ClockRing.V) :
    (PMKAutomaton.ClockSymmetry.wordElement [0,2,0,2]).val.val z=z := by
  rw [WalkSpinTransport.vector_rotation_word]
  rfl

end PMElementaryParticles.Catalogue
