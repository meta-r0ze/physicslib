import PMKAutomaton.FixedWalk
import PMElementaryParticles.TrialityWalk
import PMElementaryParticles.Catalogue

/-! Downstream table bridge: KA imports no EP module. These are bijections of
index sets and certified placement tables, not an occupied-mode intertwiner. -/
noncomputable section
namespace PMElementaryParticles.GenerationIndexBridge
open PMAction PMKAutomaton.GenerationIndex PMElementaryParticles.TrialityWalk
open PMKAutomaton.ClockRing PMElementaryParticles.ChannelPlacement
open PMKAutomaton.ClockAlignment PMKAutomaton.ClockSymmetry

theorem carrier_key_table : ∀ (c : Fin 3) (v : CarrierEvents.Carrier c),
    internalClass (sector1Embed (d4FromEps (CarrierEvents.vector v)))=(packetToKey c).val := by
  decide +kernel

theorem table :
    (∀ g : Fin 3,
      (GluedExcursions.generationAt g).val=(PMKAutomaton.GenerationClock.key g).val ∧
      placedOmittedIndex g=omittedIndex g ∧
      (GenerationEncoding.occupiedClasses (omittedIndex g)).image CarrierEvents.classLabel=
        placedCarrierClasses g) ∧
    (GenerationEncoding.occupiedClasses 0={1,2} ∧ GenerationEncoding.occupiedClasses 1={0,2} ∧
      GenerationEncoding.occupiedClasses 2={0,1}) ∧
    (placedCarrierClasses 0={1,2} ∧ placedCarrierClasses 1={2,3} ∧ placedCarrierClasses 2={1,3}) ∧
    (internalClass referenceWeight=(1,0) ∧
      internalClass (internalProjection PMSubstrate.ClockPlane.cu)=(0,1)) ∧
    (Function.Bijective omittedIndex ∧ Function.Bijective packetToKey) ∧
    (∀ (c : Fin 3) (v : CarrierEvents.Carrier c),
      internalClass (sector1Embed (d4FromEps (CarrierEvents.vector v)))=(packetToKey c).val) := by
  refine ⟨?_,packet_class_table,placed_class_table,internal_classes.2.2,index_bijections,carrier_key_table⟩
  intro g
  refine ⟨?_,rfl,placed_omission g⟩
  fin_cases g
  · simpa [PMKAutomaton.GenerationClock.key] using key_index_table.1
  · simpa [PMKAutomaton.GenerationClock.key] using key_index_table.2.1
  · simpa [PMKAutomaton.GenerationClock.key] using key_index_table.2.2.1

/-- Native class support is conserved by both existing operators. It is not
an inter-generation coupling inferred from a bare equality of Fin 3 indices. -/
theorem native_class_support (p : ℝ) (j : Fin 3) (r : ℂ) {c d : Fin 3} (h : c≠d)
    (v : CarrierEvents.Carrier c) (w : CarrierEvents.Carrier d) :
    nativeWilson r ⟨c,v⟩ ⟨d,w⟩=0 ∧ nativeLinks p j ⟨c,v⟩ ⟨d,w⟩=0 :=
  ⟨wilson_cross_class_zero r h v w,link_cross_class_zero p j h v w⟩

/-- The retained reference fixes the existing key action. It selects no
wall-incidence convention or charge for an Economy kernel. -/
theorem retained_reference {reverse : Bool} (w : fullGroup reverse)
    (h : internalClass (w.val.val referenceWeight)=internalClass referenceWeight) :
    generationAction w=1 := reference_class_fixes_generations w h

/-- Catalogue charge is indexed by its channel; the generation coordinate does
not distinguish charge and its three values do not determine the channel. -/
theorem charge_independent_of_key (g h : EPSpine.Generation) (c : PMConstants.PacketGaugeActions.Channels) :
    Catalogue.matterLabels (false,(g,c))=Catalogue.matterLabels (false,(h,c)) := rfl

/-- The same generation coordinate occurs with different catalogue charges. -/
theorem same_generation_different_charge (g : EPSpine.Generation) :
    ∃ c d : PMConstants.PacketGaugeActions.Channels,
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
    PMAction.OtherWallStationary.nullVec d k g≠0 ∧
    PMKAutomaton.FixedWalk.reverseNull d k g≠0 ∧
    ∃ c e : PMConstants.PacketGaugeActions.Channels,
      (Catalogue.matterLabels (false,(GluedExcursions.generationAt g,c))).electric ≠
        (Catalogue.matterLabels (false,(GluedExcursions.generationAt g,e))).electric := by
  exact ⟨PMAction.OtherWallStationary.null_all_labels d k hd (hk 0) (hk 1) g,
    PMKAutomaton.FixedWalk.reverse_all_labels d k hd hk g,same_generation_different_charge (GluedExcursions.generationAt g)⟩

end PMElementaryParticles.GenerationIndexBridge
