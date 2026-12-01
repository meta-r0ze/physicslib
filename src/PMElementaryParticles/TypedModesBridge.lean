import PMKAutomaton.TypedModes
import PMElementaryParticles.TrialityWalk

/-! The existing EP placement identifies the new internal factor's reference.
KA imports no EP module. This adapter uses the already aligned internal D4;
it does not put the spacetime Dirac matrices on its carrier axes. -/
noncomputable section
namespace PMElementaryParticles.TypedModesBridge
open Matrix PMKAutomaton PMKAutomaton.TypedModes PMAction
open ChannelPlacement PMKAutomaton.ClockSymmetry

def placedInternal (c : Fin 3) (v : InternalCarrier c) :=
 sector1Embed (d4FromEps (CarrierEvents.vector v))

theorem sector1_has_no_spacetime_part (w : Fin 4 → ℤ) : sectorProjection (sector1Embed w)=0 := by
 change projectorMatrix*ᵥ(AlignedSectors.alignedSectorBasis*ᵥliftSector1 w)=0
 rw [Matrix.mulVec_mulVec,projector_sectors.1,← Matrix.mulVec_mulVec]
 have hd : (diagonal (fun i : Fin 8=>if i.val<4 then (2:ℤ) else 0))*ᵥliftSector1 w=0 := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec_diagonal,liftSector1]
 rw [hd,Matrix.mulVec_zero]

theorem internal_clifford_zero (c : Fin 3) (v : InternalCarrier c) :
 AlignedSpinLift.clifford (placedInternal c v)=0 :=
 TypedModes.clifford_internal_zero _ (sector1_has_no_spacetime_part _)

theorem reference_placement : placedInternal 0 TypedModes.internalReference=TrialityWalk.referenceWeight := by
 unfold placedInternal
 rw [TypedModes.reference_axis.1]
 rfl

theorem reference_classes :
 PMSubstrate.Channels.glueClass (CarrierEvents.vector TypedModes.internalReference)=1 ∧
 internalClass (placedInternal 0 TypedModes.internalReference)=(1,0) := by
 rw [TypedModes.reference_axis.1,reference_placement]
 exact ⟨TrialityWalk.internal_classes.1,TrialityWalk.internal_classes.2.2.1⟩

theorem key_chart : ∀ g : Fin 3,
 (TypedModes.keyEquiv g).val=(GluedExcursions.generationAt g).val := by
 intro g
 fin_cases g
 · simpa [TypedModes.keyEquiv,GenerationClock.key] using TrialityWalk.key_index_table.1.symm
 · simpa [TypedModes.keyEquiv,GenerationClock.key] using TrialityWalk.key_index_table.2.1.symm
 · simpa [TypedModes.keyEquiv,GenerationClock.key] using TrialityWalk.key_index_table.2.2.1.symm

end PMElementaryParticles.TypedModesBridge
