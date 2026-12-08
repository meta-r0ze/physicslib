import PMElementaryParticles.CatalogueRecords
import PMElementaryParticles.CatalogueGauge
import PMConstants.ProgramClasses

/-!
# Vertices that act, neutral observability, and a charged threshold

**Vertex contractions.** `CatalogueRecords` shows the labels balance at the weak, colour and scalar
vertices. Here the vertex operators act:

* `weak_vertex_nonzero`: for every channel that the weak step moves, a charged weak generator
  (`CatalogueGauge.chargedWeak`) has entry `1` from the channel to its weak partner;
* `colour_vertex_nonzero`: for every quark channel and every other colour, a traceless off-diagonal
  colour generator has entry `1` from the channel to its recoloured channel;
* the scalar vertex is `massLink`, which moves a carrier from its left to its right type
  (KA `RecordLabels.massLink_flips`, `moving_on_sites`).
The spin side of the weak vertex is the V-A trace (`PMAction.VATrace.contraction`; with a massive W,
Decay `TopWidth.top_contraction` is positive).

**Neutral observability.** `neutral_matter_observable`: every electrically neutral matter channel
except the total singlet (`ProgramClasses.invisible_iff`, class 4) has a weak partner with nonzero
charge, so a weak vertex reads it. The total singlet `ν_R` has no weak or colour move; its only
vertex is the mass link to `ν_L` (`CatalogueRecords.scalar_vertex_allowed`), which the labels allow
but no channel reads: its right partner is map-invisible (FC `MassHop.neutrino_link_unread`). The
gauge modes and the scalar are read through their vertices (`CatalogueSelection.radiative_template`,
`neutral_pair`; the mass link).

**A charged threshold.** A catalogue entry is a chiral component; a record spans its left and right
channel, which share the carrier (`sameRecord`). So `e_L -> e_R` is allowed by labels at equal
energy, and stability is stated over finals that do not contain the parent's record.
`negative_threshold`: if every negatively charged colour-singlet object outside the parent's record
is heavier than the parent, every colour-singlet final without that record is heavier than the
parent: at least one final object carries negative charge (`Allowed` conserves charge) and the rest
weigh nonnegatively. For the electron the hypothesis is the FC rows (`e = 1` below `mu`, `tau`) and
the W mass; finals with coloured objects need composites (Hadrons).
-/

noncomputable section
namespace PMElementaryParticles.CatalogueVertices
open Matrix PMConstants PMConstants.PacketGaugeActions Catalogue CatalogueSelection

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

/-! ## A charged threshold -/

/-- Two catalogue entries belong to one record: same conjugation, generation and carrier (axis and
sign); a record spans its left and right channel. -/
def sameRecord : Object → Object → Prop
  | .inl (b, g, c), .inl (b', g', c') =>
      b = b' ∧ g = g' ∧ CarrierChannels.axis c = CarrierChannels.axis c' ∧
        CarrierChannels.positiveSign c = CarrierChannels.positiveSign c'
  | _, _ => False

/-- **A negatively charged parent below every other negative colour-singlet record is stable**
against every colour-singlet final that does not contain its record. -/
theorem negative_threshold (energy : Object → ℝ) (p : Object) (hp : (labels p).electric < 0)
    (hnn : ∀ o, 0 ≤ energy o)
    (hlight : ∀ o, colourSinglet o → (labels o).electric < 0 → ¬ sameRecord o p → energy p < energy o)
    (final : List Object) (hcol : ∀ o ∈ final, colourSinglet o) (ha : Allowed p final)
    (hrec : ∀ o ∈ final, ¬ sameRecord o p) :
    energy p < finalRestEnergy energy final := by
  have hsum : (final.map (readLabel .electric)).sum < 0 := by
    rw [ha.1 .electric]
    exact hp
  have hneg : ∃ o ∈ final, (labels o).electric < 0 := by
    by_contra hno
    push Not at hno
    have : 0 ≤ (final.map (readLabel .electric)).sum := by
      apply List.sum_nonneg
      intro x hx
      obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hx
      exact hno o ho
    linarith
  obtain ⟨o, ho, hoq⟩ := hneg
  have h1 := hlight o (hcol o ho) hoq (hrec o ho)
  have h2 : energy o ≤ finalRestEnergy energy final := by
    unfold finalRestEnergy
    apply List.single_le_sum
    · intro x hx
      obtain ⟨o', _, rfl⟩ := List.mem_map.mp hx
      exact hnn o'
    · exact List.mem_map_of_mem ho
  linarith

end PMElementaryParticles.CatalogueVertices
