import ParticleSubstrate.FixedWalk
import ParticleAction.TrialityWalk
import ParticleAction.Catalogue

/-! Downstream table bridge: ParticleSubstrate imports no ParticleAction module. These are bijections of
index sets and certified placement tables, not an occupied-mode intertwiner. -/
noncomputable section
namespace ParticleAction.GenerationIndexBridge
open E8Action ParticleSubstrate.GenerationIndex ParticleAction.TrialityWalk
open E8Action.ClockRing ParticleAction.ChannelPlacement
open E8Action.ClockAlignment ParticleSubstrate.ClockSymmetry

theorem carrier_key_table : ∀ (c : Fin 3) (v : CarrierEvents.Carrier c),
    internalClass (sector1Embed (d4FromEps (CarrierEvents.vector v)))=(E8Substrate.Generation.packetToKey c).val := by
  decide +kernel

theorem table :
    (∀ g : Fin 3,
      (E8Substrate.Generation.key g).val=(E8Substrate.Generation.key g).val ∧
      E8Substrate.Generation.omittedIndex g=E8Substrate.Generation.omittedIndex g ∧
      (GenerationEncoding.occupiedClasses (E8Substrate.Generation.omittedIndex g)).image CarrierEvents.classLabel=
        placedCarrierClasses g) ∧
    (GenerationEncoding.occupiedClasses 0={1,2} ∧ GenerationEncoding.occupiedClasses 1={0,2} ∧
      GenerationEncoding.occupiedClasses 2={0,1}) ∧
    (placedCarrierClasses 0={1,2} ∧ placedCarrierClasses 1={2,3} ∧ placedCarrierClasses 2={1,3}) ∧
    (internalClass referenceWeight=(1,0) ∧
      internalClass (internalProjection E8Substrate.ClockPlane.cu)=(0,1)) ∧
    (Function.Bijective E8Substrate.Generation.omittedIndex ∧ Function.Bijective E8Substrate.Generation.packetToKey) ∧
    (∀ (c : Fin 3) (v : CarrierEvents.Carrier c),
      internalClass (sector1Embed (d4FromEps (CarrierEvents.vector v)))=(E8Substrate.Generation.packetToKey c).val) := by
  refine ⟨?_,packet_class_table,placed_class_table,internal_classes.2.2,index_bijections,carrier_key_table⟩
  intro g
  exact ⟨rfl,rfl,placed_omission g⟩

/-- Typed class support is conserved by both existing operators. It is not
an inter-generation coupling inferred from a bare equality of Fin 3 indices. -/
theorem typed_class_support (j : Fin 3) (r : ℂ) {c d : Fin 3} (h : c≠d)
    (v : ParticleSubstrate.TypedModes.Mode c) (w : ParticleSubstrate.TypedModes.Mode d) :
    typedWilson r ⟨c,v⟩ ⟨d,w⟩=0 ∧ typedLinks j ⟨c,v⟩ ⟨d,w⟩=0 :=
  ⟨wilson_cross_class_zero r h v w,link_cross_class_zero j h v w⟩

/-- The retained reference fixes the existing key action. It selects no
wall-incidence convention or charge for an Economy kernel. -/
theorem retained_reference {reverse : Bool} (w : fullGroup reverse)
    (h : internalClass (w.val.val referenceWeight)=internalClass referenceWeight) :
    generationAction w=1 := reference_class_fixes_generations w h

/-- Catalogue charge is indexed by its channel; the generation coordinate does
not distinguish charge and its three values do not determine the channel. -/
theorem charge_independent_of_key (g h : E8Substrate.Generation) (c : E8Constants.PacketGaugeActions.Channels) :
    Catalogue.matterLabels (false,(g,c))=Catalogue.matterLabels (false,(h,c)) := rfl

/-- The same generation coordinate occurs with different catalogue charges. -/
theorem same_generation_different_charge (g : E8Substrate.Generation) :
    ∃ c d : E8Constants.PacketGaugeActions.Channels,
      (Catalogue.matterLabels (false,(g,c))).electric ≠ (Catalogue.matterLabels (false,(g,d))).electric := by
  refine ⟨.inr (.inr (.inl 0)),.inr (.inr (.inl 1)),?_⟩
  change (Catalogue.channelLabels (.inr (.inr (.inl 0)))).electric ≠
    (Catalogue.channelLabels (.inr (.inr (.inl 1)))).electric
  decide +kernel


/-- A generic Economy kernel occupies every generation coordinate, but no
catalogue channel is selected: each coordinate still admits distinct charges.
This proves a readout ambiguity, not a physical charge superposition. -/
theorem economy_charge_unresolved (k : Fin 3 → ℂ) (d : ℂ) (hd : d≠0)
    (hk : ∀i,k i≠0) (g : Fin 3) :
    E8Action.OtherWallStationary.nullVec d k g≠0 ∧
    ParticleSubstrate.FixedWalk.reverseNull d k g≠0 ∧
    ∃ c e : E8Constants.PacketGaugeActions.Channels,
      (Catalogue.matterLabels (false,(E8Substrate.Generation.key g,c))).electric ≠
        (Catalogue.matterLabels (false,(E8Substrate.Generation.key g,e))).electric := by
  exact ⟨E8Action.OtherWallStationary.null_all_labels d k hd (hk 0) (hk 1) g,
    ParticleSubstrate.FixedWalk.reverse_all_labels d k hd hk g,same_generation_different_charge (E8Substrate.Generation.key g)⟩

end ParticleAction.GenerationIndexBridge
