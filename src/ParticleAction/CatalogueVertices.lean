import ParticleAction.CatalogueRecords
import ParticleAction.CatalogueGauge
import E8Constants.ProgramClasses

/-!
# Vertices that act and neutral observability

**Vertex contractions.** `CatalogueRecords` shows the labels balance at the weak, colour and scalar
vertices. Here the vertex operators act:

* `weak_vertex_nonzero`: for every channel that the weak step moves, a charged weak generator
  (`CatalogueGauge.chargedWeak`) has entry `1` from the channel to its weak partner;
* `colour_vertex_nonzero`: for every quark channel and every other colour, a traceless off-diagonal
  colour generator has entry `1` from the channel to its recoloured channel;
* the scalar vertex is `massLink`, which moves a carrier from its left to its right type
  (ParticleSubstrate `RecordLabels.massLink_flips`, `moving_on_sites`).
The spin side of the weak vertex is the V-A trace (`E8Action.VATrace.contraction`; with a massive W,
Decay `TopWidth.top_contraction` is positive).

**Neutral observability.** `neutral_matter_observable`: every electrically neutral matter channel
except the total singlet (`ProgramClasses.invisible_iff`, class 4) has a weak partner with nonzero
charge, so a weak vertex reads it. The total singlet `ν_R` has no weak or colour move; its only
vertex is the mass link to `ν_L` (`CatalogueRecords.scalar_vertex_allowed`), which the labels allow
but no channel reads: its right partner is map-invisible (ParticleConstants `MassHop.neutrino_link_unread`). The
gauge modes and the scalar are read through their vertices (`CatalogueSelection.radiative_template`,
`neutral_pair`; the mass link).

**Stability.** The record-level threshold (`sameRecord`, `ThresholdStable`, `negative_threshold`)
lives in `CatalogueSelection`; the electron instance is Decay `ElectronThreshold`.
-/

noncomputable section
namespace ParticleAction.CatalogueVertices
open Matrix E8Constants E8Constants.PacketGaugeActions Catalogue CatalogueSelection

/-! ## Vertex operators act -/

/-- **The weak vertex acts**: a charged weak generator takes each moved channel to its partner. -/
theorem weak_vertex_nonzero : ∀ c : Channels, flipWeak c ≠ c →
    ∃ s : Fin 2, CatalogueGauge.chargedWeak s (flipWeak c) c = 1 := by
  intro c hc
  rcases c with ⟨k, t⟩ | ⟨k, t⟩ | t | t
  · fin_cases t
    · refine ⟨1, ?_⟩
      show CatalogueGauge.chargedWeak 1 (.inl (k, 1)) (.inl (k, 0)) = 1
      norm_num [CatalogueGauge.chargedWeak, PacketTraceForm.weakGen, block,
        Matrix.kroneckerMap_apply, Matrix.single_apply_same]
    · refine ⟨0, ?_⟩
      show CatalogueGauge.chargedWeak 0 (.inl (k, 0)) (.inl (k, 1)) = 1
      norm_num [CatalogueGauge.chargedWeak, PacketTraceForm.weakGen, block,
        Matrix.kroneckerMap_apply, Matrix.single_apply_same]
  · exact absurd rfl hc
  · fin_cases t
    · refine ⟨1, ?_⟩
      show CatalogueGauge.chargedWeak 1 (.inr (.inr (.inl 1))) (.inr (.inr (.inl 0))) = 1
      norm_num [CatalogueGauge.chargedWeak, PacketTraceForm.weakGen, block, Matrix.single_apply_same]
    · refine ⟨0, ?_⟩
      show CatalogueGauge.chargedWeak 0 (.inr (.inr (.inl 0))) (.inr (.inr (.inl 1))) = 1
      norm_num [CatalogueGauge.chargedWeak, PacketTraceForm.weakGen, block, Matrix.single_apply_same]
  · exact absurd rfl hc

/-- **The colour vertex acts**: a traceless off-diagonal generator recolours a quark channel. -/
theorem colour_vertex_nonzero (k k' : Fin 3) (t : Fin 2) (h : k' ≠ k) :
    (Matrix.single k' k (1 : ℂ)).trace = 0 ∧
      PacketTraceForm.colourGen (Matrix.single k' k 1) (.inl (k', t)) (.inl (k, t)) = 1 ∧
      PacketTraceForm.colourGen (Matrix.single k' k 1) (.inr (.inl (k', t))) (.inr (.inl (k, t))) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · exact Matrix.trace_single_eq_of_ne k' k (1 : ℂ) h
  · simp [PacketTraceForm.colourGen, block, Matrix.kroneckerMap_apply, Matrix.single_apply_same]
  · simp [PacketTraceForm.colourGen, block, Matrix.kroneckerMap_apply, Matrix.single_apply_same]

/-! ## Neutral observability -/

/-- **Every neutral matter channel but the total singlet has a charged weak partner.** -/
theorem neutral_matter_observable : ∀ c : Channels,
    CarrierChannels.electric c = 0 → ProgramClasses.classOf c ≠ 4 →
      flipWeak c ≠ c ∧ CarrierChannels.electric (flipWeak c) ≠ 0 := by
  decide +kernel

end ParticleAction.CatalogueVertices
