import HadronAction.PionExecution
import HadronAction.MesonInventory
import HadronAction.InterfaceBilling
import HadronAction.NucleonContent
import HadronSubstrate.ChannelShares
import HadronSubstrate.StrangeCarrier
import PersistenceMechanics.StateIdentity
import E8Action.Execution.MovingRecord
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Kaons as seven-line composites

The library's K allocation (`MesonLines.kaonPlus_lines`, `kaonPlus_binding_holds`) is seven part
lines plus one interface line: the `χ + σ = 7` cells of `StrangeCarrier.kaon_occupancy` are the
two colour-singlet constituent lines and the strange line's `σ = 5` direction-register lines. So
K is not a two-slot execution; it is the `n = 7` line execution on the common minimum clock
(`PionExecution.lineClock`, `lineExecution`).

**The binding.** The cover binding is excluded by `open_cover_not_coherent` and the light
`unitShare = 1/14` flip does not apply. The strange-line exchange with the light partner is the
half-turn share `ChannelShares.halfTurnShare = π/14 = CKM.s12`
(`halfTurnShare_eq_s12`); it appears in K⁰'s content as `−χ · halfTurnShare`. The derived
`strangeExchangeBinding` has that share as its coupling `J`; it is nonzero and coherent
(`strangeExchangeBinding_coherent`). This is the same object as the K⁰ content term (the price
link is proved in HadronConstants).

**K⁺'s charged line.** The K⁺ interface has capacity `π` (one line). Its charged-return work is
the same `9 − (σ − χ)α/χ` per refresh as for π⁺ (`chargedReturns_kaonPlus = 9`). However
`kaonPlusOverhead` over a refresh is `K⁺ − 7πΔ`, which is strictly larger: the line cannot carry
only the charged returns while the seven part lines are within `π`; the remaining content /
strange residual sits on the same line (`kaonPlusOverhead_eq_row`, HadronConstants
`pionPlusChargedTotal_lt_kaonPlusOverhead_refresh`). K⁰ likewise has one neutral line (its row
exceeds seven full lines).

**The seven-line split and the u→d owner.** The seven parts are indexed by
`KaonIndex = Fin χ ⊕ Fin σ`: the left summand is the `χ = 2` colour-singlet constituent lines
(the light constituent line and the s̄ constituent line) and the right summand is the s̄'s
`σ = 5` direction-register lines; `kaonIndex_card_occupancy` matches this to
`StrangeCarrier.mesonOccupancy 1 = 7`, and `kaon_lines_partition` gives the split.

Under u→d only the light constituent line changes. The extra closing time orientation of `d`
runs one additional boundary stream (`kaon_u_to_d_light_only`, `HadronAction.NucleonContent`)
and is priced `π` per refresh on the existing stream reading. The moving s̄ already covers both
time orientations (`HadronForm.cover_sbar`; `sbar_already_covers_d_extra`), so the extra
orientation of `d` is already inside the s̄'s cover and reaches no s̄ register line;
`registerLines_card_directionRegister` fixes the register count independently of the light
flavour. The stored `Content.kaon_content` slope is not derived from this local price and is
left unchanged; the shared binding/charge-load/hold/charged-return recheck is listed in the
HadronConstants TODO.
-/

noncomputable section
namespace HadronAction.KaonExecution

open PersistenceMechanics OperationalBilling
open PersistenceMechanics.PillarNecessity
open PersistenceMechanics.UnitaryPillars
open PersistenceMechanics.Execution.CompositeExecution
open E8Action.Execution.MovingRecord
open HadronAction.PionExecution

/-! ## The strange-exchange binding -/

theorem halfTurnShare_pos : HadronSubstrate.ChannelShares.halfTurnShare > 0 := by
  unfold HadronSubstrate.ChannelShares.halfTurnShare
    HadronSubstrate.ChannelShares.quarkChannels
  positivity

theorem halfTurnShare_ne_zero : HadronSubstrate.ChannelShares.halfTurnShare ≠ 0 :=
  ne_of_gt halfTurnShare_pos

/-- The s̄ ↔ light half-turn exchange share is the CKM angle `s12`. -/
theorem halfTurnShare_eq_s12' :
    HadronSubstrate.ChannelShares.halfTurnShare = ParticleTransfer.CKM.s12 :=
  HadronSubstrate.ChannelShares.halfTurnShare_eq_s12

/-- **The kaon binding.** The strange line exchanges with its light partner by a half-turn
(`ChannelShares.halfTurnShare = π/14 = CKM.s12`). The coupling is that share; it is nonzero, so
the two-component protocol is a locked eigenmode and without it the drives wind apart. -/
def strangeExchangeBinding : UnitaryProtocol :=
  movingProtocol 1 HadronSubstrate.ChannelShares.halfTurnShare
    (lightEnergy 1 HadronSubstrate.ChannelShares.halfTurnShare)
    (by norm_num)
    (lightMode 1 HadronSubstrate.ChannelShares.halfTurnShare)
    (lightMode_both 1 HadronSubstrate.ChannelShares.halfTurnShare halfTurnShare_ne_zero)

/-- The binding's coupling is the half-turn share: the s̄ ↔ light exchange is the coupling. -/
theorem strangeExchangeBinding_coupling :
    strangeExchangeBinding.J = (HadronSubstrate.ChannelShares.halfTurnShare : ℂ) := rfl

theorem strangeExchangeBinding_coupling_s12 :
    strangeExchangeBinding.J = (ParticleTransfer.CKM.s12 : ℂ) := by
  rw [strangeExchangeBinding_coupling, halfTurnShare_eq_s12']

theorem strangeExchangeBinding_ne_zero : strangeExchangeBinding.J ≠ 0 := by
  rw [strangeExchangeBinding_coupling]
  exact Complex.ofReal_ne_zero.mpr halfTurnShare_ne_zero

/-- **The kaon binding is coherent.** -/
theorem strangeExchangeBinding_coherent : strangeExchangeBinding.Coherent :=
  movingProtocol_coherent 1 HadronSubstrate.ChannelShares.halfTurnShare
    (lightEnergy 1 HadronSubstrate.ChannelShares.halfTurnShare)
    (by norm_num)
    (lightMode 1 HadronSubstrate.ChannelShares.halfTurnShare)
    (lightMode_both 1 HadronSubstrate.ChannelShares.halfTurnShare halfTurnShare_ne_zero)
    halfTurnShare_ne_zero

/-! ## The constituent and register split of the seven lines -/

/-- The kaon's seven line parts are the `χ = 2` colour-singlet constituent lines
(the left summand) and the `σ = 5` direction-register lines of the moving strange
carrier (the right summand). -/
abbrev KaonIndex :=
  Fin E8Substrate.E8Values.chi ⊕ Fin E8Substrate.E8Values.sigma

/-- The split has the occupancy `χ + σ = 7` predicted by `mesonOccupancy`. -/
theorem kaonIndex_card_occupancy :
    Fintype.card KaonIndex = HadronSubstrate.StrangeCarrier.mesonOccupancy 1 := by
  unfold KaonIndex HadronSubstrate.StrangeCarrier.mesonOccupancy
    HadronSubstrate.StrangeCarrier.singletBase
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  rfl

theorem kaonIndex_card_seven : Fintype.card KaonIndex = 7 := by
  rw [kaonIndex_card_occupancy]
  exact HadronSubstrate.StrangeCarrier.kaon_occupancy

instance kaonIndexCardNeZero : NeZero (Fintype.card KaonIndex) :=
  ⟨by rw [kaonIndex_card_seven]; decide⟩

/-- Canonical transport from the split index to the `Fin` index required by the core
`CompositeExecution`. This is not a second part index; all kaon definitions use `KaonIndex`. -/
noncomputable def kaonIndexEquiv :
    KaonIndex ≃ Fin (Fintype.card KaonIndex) :=
  Fintype.equivFin KaonIndex

/-- The supplied light parameters transported to the core `Fin` execution index. -/
def kaonQ (q : KaonIndex → LightParams) :
    Fin (Fintype.card KaonIndex) → LightParams :=
  fun i => q (kaonIndexEquiv.symm i)

/-- The same transport to the row-level `linesComposite` index `Fin (6 + 1)`
(identified with `Fintype.card KaonIndex = 7`). This is a compatibility transport, not a
second part index; all kaon definitions use `KaonIndex`. -/
def kaonQRow (q : KaonIndex → LightParams) : Fin (6 + 1) → LightParams :=
  fun i => q (kaonIndexEquiv.symm (Fin.cast kaonIndex_card_seven.symm i))

/-- One kaon line record at the split index. -/
def kaonLine (q : KaonIndex → LightParams) (τ : ℝ) (hτ : 0 < τ)
    (i : KaonIndex) := (q i).record τ hτ

theorem kaonLine_demand (q : KaonIndex → LightParams) (τ : ℝ) (hτ : 0 < τ)
    (i : KaonIndex) :
    (kaonLine q τ hτ i).model.demand = lightEnergy (q i).ε (q i).m * τ := rfl

theorem kaonQ_sum (f : KaonIndex → ℝ) :
    (∑ i : Fin (Fintype.card KaonIndex), f (kaonIndexEquiv.symm i)) =
      ∑ i : KaonIndex, f i := by
  simpa using (Equiv.sum_comp kaonIndexEquiv.symm f)

/-- The two colour-singlet constituent lines. -/
def constituentLines : Finset KaonIndex := Finset.univ.image Sum.inl

/-- The five s̄ direction-register lines. -/
def registerLines : Finset KaonIndex := Finset.univ.image Sum.inr

theorem constituentLines_card :
    constituentLines.card = E8Substrate.E8Values.chi := by
  unfold constituentLines
  rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ,
    Fintype.card_fin]

theorem registerLines_card :
    registerLines.card = E8Substrate.E8Values.sigma := by
  unfold registerLines
  rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ,
    Fintype.card_fin]

theorem registerLines_card_directionRegister :
    registerLines.card =
      (E8Constants.CarrierDirectionRegister.directionRegister true).card := by
  rw [registerLines_card, E8Constants.CarrierDirectionRegister.line_register_card]

theorem kaon_lines_partition :
    constituentLines ∪ registerLines = Finset.univ ∧
      Disjoint constituentLines registerLines ∧
      constituentLines.card + registerLines.card =
        HadronSubstrate.StrangeCarrier.mesonOccupancy 1 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i
    constructor
    · intro _; exact Finset.mem_univ i
    · intro _
      apply Finset.mem_union.mpr
      cases i with
      | inl j =>
          left
          exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
      | inr j =>
          right
          exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
  · rw [Finset.disjoint_left]
    intro i hi hj
    cases i with
    | inl j =>
        rw [constituentLines, Finset.mem_image] at hi
        rw [registerLines, Finset.mem_image] at hj
        rcases hi with ⟨a, -, ha⟩
        rcases hj with ⟨b, -, hb⟩
        cases (hb.trans ha.symm)
    | inr j =>
        rw [constituentLines, Finset.mem_image] at hi
        rw [registerLines, Finset.mem_image] at hj
        rcases hi with ⟨a, -, ha⟩
        rcases hj with ⟨b, -, hb⟩
        cases (ha.trans hb.symm)
  · rw [constituentLines_card, registerLines_card]
    unfold HadronSubstrate.StrangeCarrier.mesonOccupancy
      HadronSubstrate.StrangeCarrier.singletBase
    simp [E8Constants.CarrierDirectionRegister.directions]

/-- The light constituent line is the first of the two colour-singlet lines (the
composite catalogue order `[light, s̄]`). -/
def lightLine : KaonIndex :=
  Sum.inl ⟨0, by rw [E8Substrate.E8Values.chi_eq]; norm_num⟩

/-- The s̄ constituent line is the second colour-singlet line. -/
def strangeLine : KaonIndex :=
  Sum.inl ⟨1, by rw [E8Substrate.E8Values.chi_eq]; norm_num⟩

theorem lightLine_mem_constituent : lightLine ∈ constituentLines :=
  Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩

theorem strangeLine_mem_constituent : strangeLine ∈ constituentLines :=
  Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩

theorem lightLine_ne_strangeLine : lightLine ≠ strangeLine := by
  decide +kernel

/-- Closing orientations on which a constituent's cover is nonzero. -/
def coverOrientations (o : ParticleAction.Catalogue.Object) : Finset Bool :=
  Finset.univ.filter fun t => HadronAction.HadronForm.cover o t ≠ 0

theorem sbar_coverOrientations (c : Fin 3) :
    coverOrientations (HadronSubstrate.Composite.sbar c) = Finset.univ := by
  ext t
  simp [coverOrientations, HadronAction.HadronForm.cover_sbar]

theorem d_coverOrientations (c : Fin 3) :
    coverOrientations (HadronSubstrate.Composite.d c) = Finset.univ := by
  ext t
  simp [coverOrientations, HadronAction.HadronForm.cover_d]

/-- **The d's extra closing orientation does not reach the s̄ register lines.** The moving s̄
already covers both time orientations, so the second orientation of d is already in the s̄'s
covered set; no register address is added. -/
theorem sbar_already_covers_d_extra (c : Fin 3) :
    coverOrientations (HadronSubstrate.Composite.d c) \
      coverOrientations (HadronSubstrate.Composite.sbar c) = ∅ := by
  rw [d_coverOrientations, sbar_coverOrientations, Finset.sdiff_self]

/-- **Only the light constituent line changes under u → d.** The extra operation is one closing
stream on the light constituent line, priced `π` by the stream reading; the s̄ constituent and its
σ register lines have the same s̄ cover (both orientations) and register cardinality. -/
theorem kaon_u_to_d_light_only
    (e : Bool ≃ ParticleConstants.BoundaryInterface.Stream) (c : Fin 3) :
    (ParticleConstants.LightPair.runStreams e (.inl (c, 1)) (.inr (.inl (c, 1))) \
        ParticleConstants.LightPair.runStreams e (.inl (c, 0)) (.inr (.inl (c, 0)))).card = 1 ∧
      (∑ s ∈ ParticleConstants.LightPair.runStreams e (.inl (c, 1)) (.inr (.inl (c, 1))) \
          ParticleConstants.LightPair.runStreams e (.inl (c, 0)) (.inr (.inl (c, 0))),
          ParticleConstants.BoundaryInterface.streamPrice s) = Real.pi ∧
      coverOrientations (HadronSubstrate.Composite.d c) \
        coverOrientations (HadronSubstrate.Composite.sbar c) = ∅ ∧
      registerLines.card =
        (E8Constants.CarrierDirectionRegister.directionRegister true).card :=
  ⟨HadronAction.NucleonContent.u_to_d_stream_increment_card e c,
    HadronAction.NucleonContent.u_to_d_stream_cost e c,
    sbar_already_covers_d_extra c,
    registerLines_card_directionRegister⟩

/-- Every line other than the light constituent line keeps its owned record when the light
constituent's parameters are the only ones changed; in particular the s̄ constituent and all
σ register lines are unchanged. -/
theorem kaon_u_to_d_only_light_line
    (q q' : KaonIndex → LightParams) (τ : ℝ) (hτ : 0 < τ)
    (h : ∀ i : KaonIndex, i ≠ lightLine → q' i = q i) :
    ∀ i : KaonIndex, i ≠ lightLine → kaonLine q' τ hτ i = kaonLine q τ hτ i := by
  intro i hi
  simp [kaonLine, h i hi]

theorem registerLines_ne_lightLine {i : KaonIndex} (hi : i ∈ registerLines) :
    i ≠ lightLine := by
  intro h
  subst h
  exact (Finset.disjoint_left.mp (kaon_lines_partition.2.1))
    lightLine_mem_constituent hi

/-- All σ register lines and the s̄ constituent line are unchanged under u→d; only the light
constituent line is the changed slot. -/
theorem kaon_u_to_d_register_lines_unchanged
    (q q' : KaonIndex → LightParams) (τ : ℝ) (hτ : 0 < τ)
    (h : ∀ i : KaonIndex, i ≠ lightLine → q' i = q i) :
    (∀ i ∈ registerLines, kaonLine q' τ hτ i = kaonLine q τ hτ i) ∧
      kaonLine q' τ hτ strangeLine = kaonLine q τ hτ strangeLine :=
  ⟨fun i hi => kaon_u_to_d_only_light_line q q' τ hτ h i (registerLines_ne_lightLine hi),
    kaon_u_to_d_only_light_line q q' τ hτ h strangeLine lightLine_ne_strangeLine.symm⟩

/-! ## K⁺ and K⁰ executions: seven line parts, one interface line -/

/-- One interface line for a seven-part kaon. -/
def kaonInterface (ov : ℝ) (hov : 0 ≤ ov) :
    PersistenceMechanics.Execution.Interface (Fintype.card KaonIndex)
      (Fin (Fintype.card KaonIndex)) :=
  lineInterfaceWithCapacity (n := Fintype.card KaonIndex) ov hov Real.pi

/-- The K⁺ execution: seven line parts on the split index, the derived strange-exchange
binding, one interface line. -/
def kaonPlusExecution (q : KaonIndex → LightParams) (τ : ℝ) (hτ : 0 < τ)
    (ov : ℝ) (hov : 0 ≤ ov) (d : ℝ) (hd : d ≠ 0) (θ : ℝ) (hθ : 0 < θ) :=
  lineExecution (kaonQ q) τ hτ strangeExchangeBinding (kaonInterface ov hov) d hd θ hθ

/-- The K⁰ execution: the same seven parts and binding, one neutral line (its row also exceeds
seven full lines). -/
def kaon0Execution (q : KaonIndex → LightParams) (τ : ℝ) (hτ : 0 < τ)
    (ov : ℝ) (hov : 0 ≤ ov) (d : ℝ) (hd : d ≠ 0) (θ : ℝ) (hθ : 0 < θ) :=
  lineExecution (kaonQ q) τ hτ strangeExchangeBinding (kaonInterface ov hov) d hd θ hθ

theorem kaonPlus_linked (q : KaonIndex → LightParams) (τ : ℝ) (hτ : 0 < τ)
    (ov : ℝ) (hov : 0 ≤ ov) (d : ℝ) (hd : d ≠ 0) (θ : ℝ) (hθ : 0 < θ) :
    (kaonPlusExecution q τ hτ ov hov d hd θ hθ).WholeLinked :=
  lineExecution_linked (kaonQ q) τ hτ strangeExchangeBinding (kaonInterface ov hov) d hd θ hθ

theorem kaon0_linked (q : KaonIndex → LightParams) (τ : ℝ) (hτ : 0 < τ)
    (ov : ℝ) (hov : 0 ≤ ov) (d : ℝ) (hd : d ≠ 0) (θ : ℝ) (hθ : 0 < θ) :
    (kaon0Execution q τ hτ ov hov d hd θ hθ).WholeLinked :=
  lineExecution_linked (kaonQ q) τ hτ strangeExchangeBinding (kaonInterface ov hov) d hd θ hθ

theorem kaonPlus_pillars (q : KaonIndex → LightParams) (τ : ℝ) (hτ : 0 < τ)
    (ov : ℝ) (hov : 0 ≤ ov) (d : ℝ) (hd : d ≠ 0) (θ : ℝ) (hθ : 0 < θ)
    (hπ : θ ≤ Real.pi) :
    let m := (kaonPlusExecution q τ hτ ov hov d hd θ hθ).whole.model
    Capacity m ∧ Margin m ∧ Map m ∧ Protocol m ∧ Toll m ∧ Governor m :=
  lineExecution_pillars (kaonQ q) τ hτ strangeExchangeBinding (kaonInterface ov hov) d hd θ hθ hπ

theorem kaon0_pillars (q : KaonIndex → LightParams) (τ : ℝ) (hτ : 0 < τ)
    (ov : ℝ) (hov : 0 ≤ ov) (d : ℝ) (hd : d ≠ 0) (θ : ℝ) (hθ : 0 < θ)
    (hπ : θ ≤ Real.pi) :
    let m := (kaon0Execution q τ hτ ov hov d hd θ hθ).whole.model
    Capacity m ∧ Margin m ∧ Map m ∧ Protocol m ∧ Toll m ∧ Governor m :=
  lineExecution_pillars (kaonQ q) τ hτ strangeExchangeBinding (kaonInterface ov hov) d hd θ hθ hπ

theorem kaonPlus_persists (q : KaonIndex → LightParams) (τ : ℝ) (hτ : 0 < τ)
    (ov : ℝ) (hov : 0 ≤ ov) (d : ℝ) (hd : d ≠ 0) (θ : ℝ) (hθ : 0 < θ)
    (hπ : θ ≤ Real.pi)
    (hq : ∀ i, lightEnergy (q i).ε (q i).m * τ ≤ Real.pi)
    (hfit : ov ≤ Real.pi + (7 * Real.pi - ∑ i : KaonIndex,
      lightEnergy (q i).ε (q i).m * τ)) :
    (kaonPlusExecution q τ hτ ov hov d hd θ hθ).Persists := by
  have hq' : ∀ i : Fin (Fintype.card KaonIndex),
      lightEnergy ((kaonQ q) i).ε ((kaonQ q) i).m * τ ≤ Real.pi :=
    fun i => hq (kaonIndexEquiv.symm i)
  have hsum : (∑ i : Fin (Fintype.card KaonIndex),
      lightEnergy ((kaonQ q) i).ε ((kaonQ q) i).m * τ) =
      ∑ i : KaonIndex, lightEnergy (q i).ε (q i).m * τ := by
    simpa [kaonQ] using kaonQ_sum (fun i => lightEnergy (q i).ε (q i).m * τ)
  have hcard : (Fintype.card KaonIndex : ℝ) = 7 := by
    rw [kaonIndex_card_seven]; norm_num
  have hfit' : ov ≤ Real.pi + ((Fintype.card KaonIndex : ℝ) * Real.pi -
      ∑ i : Fin (Fintype.card KaonIndex),
        lightEnergy ((kaonQ q) i).ε ((kaonQ q) i).m * τ) := by
    rw [hsum, hcard]
    simpa using hfit
  exact lineExecution_persists (kaonQ q) τ hτ strangeExchangeBinding (kaonInterface ov hov)
    d hd θ hθ strangeExchangeBinding_coherent hπ hq' hfit' rfl rfl rfl rfl

theorem kaon0_persists (q : KaonIndex → LightParams) (τ : ℝ) (hτ : 0 < τ)
    (ov : ℝ) (hov : 0 ≤ ov) (d : ℝ) (hd : d ≠ 0) (θ : ℝ) (hθ : 0 < θ)
    (hπ : θ ≤ Real.pi)
    (hq : ∀ i, lightEnergy (q i).ε (q i).m * τ ≤ Real.pi)
    (hfit : ov ≤ Real.pi + (7 * Real.pi - ∑ i : KaonIndex,
      lightEnergy (q i).ε (q i).m * τ)) :
    (kaon0Execution q τ hτ ov hov d hd θ hθ).Persists := by
  have hq' : ∀ i : Fin (Fintype.card KaonIndex),
      lightEnergy ((kaonQ q) i).ε ((kaonQ q) i).m * τ ≤ Real.pi :=
    fun i => hq (kaonIndexEquiv.symm i)
  have hsum : (∑ i : Fin (Fintype.card KaonIndex),
      lightEnergy ((kaonQ q) i).ε ((kaonQ q) i).m * τ) =
      ∑ i : KaonIndex, lightEnergy (q i).ε (q i).m * τ := by
    simpa [kaonQ] using kaonQ_sum (fun i => lightEnergy (q i).ε (q i).m * τ)
  have hcard : (Fintype.card KaonIndex : ℝ) = 7 := by
    rw [kaonIndex_card_seven]; norm_num
  have hfit' : ov ≤ Real.pi + ((Fintype.card KaonIndex : ℝ) * Real.pi -
      ∑ i : Fin (Fintype.card KaonIndex),
        lightEnergy ((kaonQ q) i).ε ((kaonQ q) i).m * τ) := by
    rw [hsum, hcard]
    simpa using hfit
  exact lineExecution_persists (kaonQ q) τ hτ strangeExchangeBinding (kaonInterface ov hov)
    d hd θ hθ strangeExchangeBinding_coherent hπ hq' hfit' rfl rfl rfl rfl

/-! ## Kaon catch-all owner hooks -/

/-- Owners of the seven-line kaon inventory: the split constituent/register lines, the binding,
the interface. -/
abbrev KaonOwner := KaonIndex ⊕ Bool

/-- The seven line mode visits per refresh, priced at their occupied demand. -/
def kaonPartVisits (q : KaonIndex → LightParams) (τ : ℝ) (hτ : 0 < τ) :
    OperationalBilling.Cycle (Fin 43 × KaonIndex) KaonOwner 43 where
  slot := Prod.fst
  owner := fun op => Sum.inl op.2
  price := fun op => (kaonLine q τ hτ op.2).model.demand
  price_nonneg := fun op => (kaonLine q τ hτ op.2).model.demand_nonneg

/-- The binding account, one symbolic nonnegative operation per tick. -/
def kaonBindingOps (ov : ℝ) (hov : 0 ≤ ov) :
    OperationalBilling.Cycle (Fin 43) KaonOwner 43 where
  slot := id
  owner := fun _ => Sum.inr false
  price := fun _ => ov
  price_nonneg := fun _ => hov

/-- One interface line, interface-owned. -/
def kaonInterfaceOps (p : ℝ) (hp : 0 ≤ p) :
    OperationalBilling.Cycle (Fin 43 × Fin 1) KaonOwner 43 :=
  NucleonInventory.interfaceLinesFor (Sum.inr true : KaonOwner) (fun _ => p) (fun _ => hp)

/-- A kaon refresh inventory: seven line visits on the split index, the binding account, one
interface line. -/
def kaonCycle (q : KaonIndex → LightParams) (τ : ℝ) (hτ : 0 < τ)
    (ov : ℝ) (hov : 0 ≤ ov) (linePrice : ℝ) (hline : 0 ≤ linePrice) :
    OperationalBilling.Cycle (((Fin 43 × KaonIndex) ⊕ Fin 43) ⊕ (Fin 43 × Fin 1))
      KaonOwner 43 :=
  ((kaonPartVisits q τ hτ).append (kaonBindingOps ov hov)).append
    (kaonInterfaceOps linePrice hline)

theorem workAt_append {Op₁ Op₂ Account : Type*} [Fintype Op₁] [Fintype Op₂]
    (B₁ : OperationalBilling.Cycle Op₁ Account 43) (B₂ : OperationalBilling.Cycle Op₂ Account 43)
    (t : Fin 43) :
    (B₁.append B₂).workAt t = B₁.workAt t + B₂.workAt t := by
  unfold OperationalBilling.Cycle.workAt OperationalBilling.Cycle.append
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rfl

theorem kaonPartVisits_workAt (q : KaonIndex → LightParams) (τ : ℝ) (hτ : 0 < τ)
    (t : Fin 43) :
    (kaonPartVisits q τ hτ).workAt t =
      ∑ i : KaonIndex, (kaonLine q τ hτ i).model.demand := by
  unfold OperationalBilling.Cycle.workAt kaonPartVisits
  rw [Fintype.sum_prod_type, Finset.sum_eq_single t]
  · simp
  · intro s _ hs
    simp [hs]
  · simp

theorem kaonBindingOps_workAt (ov : ℝ) (hov : 0 ≤ ov) (t : Fin 43) :
    (kaonBindingOps ov hov).workAt t = ov := by
  unfold OperationalBilling.Cycle.workAt kaonBindingOps
  rw [Finset.sum_eq_single t]
  · simp
  · intro s _ hs
    simp [hs]
  · simp

theorem kaonInterfaceOps_workAt (p : ℝ) (hp : 0 ≤ p) (t : Fin 43) :
    (kaonInterfaceOps p hp).workAt t = p := by
  unfold kaonInterfaceOps
  rw [NucleonInventory.line_workFor]
  simp

theorem kaonCycle_workAt (q : KaonIndex → LightParams) (τ : ℝ) (hτ : 0 < τ)
    (ov : ℝ) (hov : 0 ≤ ov) (linePrice : ℝ) (hline : 0 ≤ linePrice) (t : Fin 43) :
    (kaonCycle q τ hτ ov hov linePrice hline).workAt t =
      (∑ i : KaonIndex, (kaonLine q τ hτ i).model.demand) + ov + linePrice := by
  unfold kaonCycle
  rw [workAt_append, workAt_append, kaonPartVisits_workAt, kaonBindingOps_workAt,
    kaonInterfaceOps_workAt]

theorem kaonCycle_total (q : KaonIndex → LightParams) (τ : ℝ) (hτ : 0 < τ)
    (ov : ℝ) (hov : 0 ≤ ov) (linePrice : ℝ) (hline : 0 ≤ linePrice) :
    (∑ op, (kaonCycle q τ hτ ov hov linePrice hline).price op) =
      (E8Substrate.E8Values.Delta : ℝ) *
        ((∑ i : KaonIndex, (kaonLine q τ hτ i).model.demand) + ov + linePrice) := by
  rw [← OperationalBilling.Cycle.workAt_total]
  simp only [kaonCycle_workAt, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, E8Substrate.E8Values.Delta_eq]

/-- The kaon interface operations preserve the seven-part common clock. -/
theorem kaonInterfaceOps_preserves_clock (q : KaonIndex → LightParams) (τ : ℝ) (hτ : 0 < τ)
    (p : ℝ) (hp : 0 ≤ p) (op : Fin 43 × Fin 1) :
    (classifiedCycle (kaonInterfaceOps p hp) lineClock
      (fun _ => lineAtTick (kaonQ q) τ hτ 0)
      (fun _ => lineAtTick (kaonQ q) τ hτ 0)).owner op = false := by
  simp [classifiedCycle]

/-! ## Valid returns with all the kaon's held readings -/

open E8Constants.CarrierDirectionRegister in
/-- A candidate state of a line-bearing meson: colour pair, line orientation, direction. -/
abbrev KaonConfig :=
  HadronAction.MesonInventory.ColourState × Bool × E8Constants.CarrierDirectionRegister.Direction

theorem heldReading_kaonPlus :
    HadronAction.HadronForm.heldReading HadronSubstrate.Composite.kaonPlus = id := by
  unfold HadronAction.HadronForm.heldReading
  simp [HadronAction.HadronForm.kaonPlus_open]

theorem heldReading_kaon0 :
    HadronAction.HadronForm.heldReading HadronSubstrate.Composite.kaon0 = id := by
  unfold HadronAction.HadronForm.heldReading
  simp [HadronAction.HadronForm.kaon0_open]

/-- The readings K⁺ actually holds: colour-blind electric, the open orientation
(`heldReading kaonPlus = id`) and the s̄ direction register. -/
def kaonHeldReading :
    KaonConfig → Unit × Bool × E8Constants.CarrierDirectionRegister.Direction :=
  fun x => ((), HadronAction.HadronForm.heldReading HadronSubstrate.Composite.kaonPlus x.2.1,
    x.2.2)

/-- **The valid colour returns of K⁺ are still nine.** The orientation and direction readings
do not depend on the colour state, so over each held non-colour state all nine q q̄ colour states
remain valid: the held readings of a line-bearing open meson do not separate colour states. -/
theorem kaon_held_valid_returns
    (r : HadronAction.MesonInventory.ColourState)
    (d : E8Constants.CarrierDirectionRegister.Direction) :
    let S := PersistenceMechanics.StateIdentity.validReturns kaonHeldReading
      (Finset.univ : Finset KaonConfig)
      ((r, true, d) : KaonConfig)
    S.card = 9 ∧ (S.image Prod.fst).card = 9 := by
  intro S
  have hS : S = Finset.univ.filter (fun x : KaonConfig =>
      x.2.1 = true ∧ x.2.2 = d) := by
    ext x
    rcases x with ⟨c, o, dd⟩
    simp [S, PersistenceMechanics.StateIdentity.validReturns, kaonHeldReading,
      heldReading_kaonPlus]
  have hprod : S = (Finset.univ : Finset HadronAction.MesonInventory.ColourState) ×ˢ
      ({true} : Finset Bool) ×ˢ ({d} : Finset E8Constants.CarrierDirectionRegister.Direction) := by
    ext x
    rcases x with ⟨c, o, dd⟩
    constructor
    · intro h
      have h' : o = true ∧ dd = d := by
        simpa [hS] using h
      simp [h'.1, h'.2.symm]
    · intro h
      have h' : o = true ∧ d = dd := by
        simpa using h
      simpa [hS] using And.intro h'.1 h'.2.symm 
  constructor
  · rw [hprod]
    simp [HadronAction.MesonInventory.ColourState]
  · have himg : S.image Prod.fst =
        (Finset.univ : Finset HadronAction.MesonInventory.ColourState) := by
      ext c
      constructor
      · intro _; exact Finset.mem_univ c
      · intro _
        have hx : ((c, true, d) : KaonConfig) ∈ S := by
          simp [hS]
        exact Finset.mem_image.mpr ⟨((c, true, d) : KaonConfig), hx, rfl⟩
    rw [himg]
    simp [HadronAction.MesonInventory.ColourState]

end HadronAction.KaonExecution
