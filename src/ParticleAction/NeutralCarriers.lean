import ParticleSubstrate.SectorPillars
import ParticleAction.NodeBoundary
import E8Constants.GaugeWalkBudget
import ParticleAction.MassHop
import ParticleSubstrate.SilentFrame
import ParticleAction.Transfer.FirstTransfer
import ParticleAction.Transfer.ExchangeConventions
import PersistenceMechanics.LockedChannel
import ParticleSubstrate.SubstrateSchedule
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import ParticleAction.VacancyProjection
import ParticleAction.WalkCharge
import E8Constants.DepthEvents

/-! # Neutral carrier geometry

* Endpoint and lock: the static neutral endpoint is the locked singlet
  (`endpoint`, `occupied_zero`, `gauge_fixed`, `locked_cycle`).
* Bν, Reversible Encoding: internal offsets and clock readings
  (`internal_readings`, `relative_steps`).
* Aν, Capacity Partitioning: residual services and the silent comparison routes
  (`residual_reach`, `offset_carriers`, `offset_service`, `no_vector_claim`,
  `charged_address`, `silent_inventory`, `silent_minimum`, `silent_paths`,
  `direct_moving_path`).
* Cν, Impedance Matching: the active relay and its clock tests
  (`internal_cycle`, `activeRelay`, `relay_pack`, `relay_needs_tag`, `relay_turn`,
  `drift_commutant`, `paired_matches`, `whole_edge_separated`).
-/
noncomputable section
namespace ParticleAction.NeutralCarriers
open Matrix ParticleAction ParticleAction.ProtocolInventory ParticleAction.MassHop
open E8Constants.PacketGaugeActions E8Constants.CarrierChannels

/-- On the static bank electric neutrality picks exactly the unread partner. -/
theorem endpoint : ∀ c : Channels, active c = false →
    (electric c = electric WalkCharge.neutrino ↔ c = leptonR 0) := by
  decide +kernel

/-- Each generation pair may have an arbitrary effective link. Even charged
intermediates cannot supply an occupied static endpoint if the net link
commutes with charge and has no external charge leg. -/
theorem occupied_zero (Y : Fin 3 → Fin 3 → Matrix Channels Channels ℂ)
    (hq : ∀ i j, WalkCharge.charge * Y i j = Y i j * WalkCharge.charge)
    (i j : Fin 3) (c : Channels) (hs : active c = false) (ho : baseProtocol c ≠ none) :
    Y i j WalkCharge.neutrino c = 0 := by
  have hn : electric WalkCharge.neutrino ≠ electric c := by
    intro he
    rw [(endpoint c hs).mp he.symm] at ho
    exact ho rfl
  have h := (WalkCharge.charge_blocks _).mp (hq i j) WalkCharge.neutrino c
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast sub_ne_zero.mpr hn)

/-- The only neutral static endpoint is fixed by each finite packet
gauge operation, including arbitrary weak and colour controls. -/
theorem gauge_fixed (U : Matrix (Fin 2) (Fin 2) ℂ) (V : Matrix (Fin 3) (Fin 3) ℂ)
    (t : ℝ) (z : ℂ) :
    (weak U * E8Constants.PacketGaugeActions.colour V * hypercharge t) *ᵥ
      Pi.single (leptonR 0) z = Pi.single (leptonR 0) z := by
  have hw : weak U *ᵥ Pi.single (leptonR 0) z = Pi.single (leptonR 0) z := by
    funext i
    rcases i with i | i | i | i <;>
      simp [weak, block, mulVec_single, leptonR, fromBlocks, Pi.single_apply, one_apply]
  have hc : E8Constants.PacketGaugeActions.colour V *ᵥ Pi.single (leptonR 0) z =
      Pi.single (leptonR 0) z := by
    funext i
    rcases i with i | i | i | i <;>
      simp [E8Constants.PacketGaugeActions.colour, block, mulVec_single, leptonR,
        fromBlocks, Pi.single_apply, one_apply]
  have hh : hypercharge t *ᵥ Pi.single (leptonR 0) z = Pi.single (leptonR 0) z := by
    funext i
    by_cases hi : i = leptonR 0
    · subst i
      simp [VacancyProjection.hypercharge_eq_diagonal, mulVec_diagonal, leptonR,
        E8Constants.ChannelOccupancy.hyperchargeThirds_apply]
    · simp [VacancyProjection.hypercharge_eq_diagonal, mulVec_diagonal, hi]
  rw [← mulVec_mulVec, hh, ← mulVec_mulVec, hc, hw]

open E8Action

open E8Action.ClockRing ParticleAction.EPLabelGen

/-- Active neutral channels in reference, clock and third order. -/
theorem internal_readings :
    clockReading (channelE8Gen 1 (leptonL 0)) = -4 ∧
    clockReading (channelE8Gen 0 (leptonL 0)) = -5 ∧
    clockReading (channelE8Gen 2 (leptonL 0)) = -7 := by
  decide +kernel

/-- Signed shortest displacement on the internal clock, relative to the
maintained channel. The generation indices are placement indices. -/
def relativeSteps (g : Fin 3) : ℤ :=
  (clockReading (channelE8Gen g (leptonL 0)) -
    clockReading (channelE8Gen 1 (leptonL 0))).valMinAbs

theorem relative_steps :
    relativeSteps 1 = 0 ∧ relativeSteps 0 = -1 ∧ relativeSteps 2 = -3 := by
  unfold relativeSteps
  rw [internal_readings.1, internal_readings.2.1, internal_readings.2.2]
  decide +kernel

/-- The cycle closes in projected coordinates. At each junction the two
channel labels are distinct, so this equality supplies no carrier update. -/
theorem internal_cycle :
    channelE8Gen 1 (leptonR 0) = channelE8Gen 0 (leptonL 0) ∧
    channelE8Gen 0 (leptonR 0) = channelE8Gen 2 (leptonL 0) ∧
    channelE8Gen 2 (leptonR 0) = channelE8Gen 1 (leptonL 0) ∧
    leptonR 0 ≠ leptonL 0 ∧
    (clockReading (channelE8Gen 1 (leptonR 0)) - clockReading (channelE8Gen 1 (leptonL 0)),
     clockReading (channelE8Gen 0 (leptonR 0)) - clockReading (channelE8Gen 0 (leptonL 0)),
     clockReading (channelE8Gen 2 (leptonR 0)) - clockReading (channelE8Gen 2 (leptonL 0))) =
      (-1, -2, 3) := by
  decide +kernel

/-- Even granting free relabelling at all three junctions, the literal
three-link path through the locked partner has zero amplitude. This
excludes reading it as three open admittance layers. A separate active
relay would need its own update and compulsory crossings. -/
theorem locked_cycle (U : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (hu : ∀ g, (U g)ᴴ * U g = 1)
    (hl : ∀ g, ∀ ψ : Fin 2 → ℂ, (U g *ᵥ ψ) 1 = ψ 1) :
    U 1 1 0 * U 0 1 0 * U 2 1 0 = 0 ∧
    0 < E8Constants.DepthEvents.crossProb E8Substrate.causalCoupling 3 := by
  rw [(PersistenceMechanics.LockedChannel.locked_channel_decouples
    (U 1) (hu 1) (hl 1)).2, zero_mul, zero_mul, E8Constants.DepthEvents.required_handoffs]
  exact ⟨rfl, pow_pos E8Substrate.causalCoupling_bounds.1 _⟩

open ParticleSubstrate.SubstrateSchedule

/-- Under one sector per non-reference pair, count the services accessible
by class before any charged bookings. Each pair excludes one nonzero class.
The common twelve are a single pool. Adding both twenties double counts it. -/
theorem residual_reach {o : Choice} (C : VectorChart o)
    (hs : o = ![1, 2] ∨ o = ![2, 1]) :
    ((remaining C.axisBooking).filter fun x => serviceClass o x ≠ 2).card = 20 ∧
    ((remaining C.axisBooking).filter fun x => serviceClass o x ≠ 1).card = 20 ∧
    ((remaining C.axisBooking).filter fun x => serviceClass o x = 0).card = 12 := by
  have count (P : Fin 3 → Prop) [DecidablePred P] (h : P 0) :
      ((remaining C.axisBooking).filter fun x => P (serviceClass o x)).card =
      (Finset.univ.filter fun x => P (serviceClass o x)).card - 4 := by
    have sub : C.axisBooking ⊆ Finset.univ.filter fun x => P (serviceClass o x) := by
      intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (C.witness.1 x hx).symm ▸ h⟩
    have eq : (remaining C.axisBooking).filter (fun x => P (serviceClass o x)) =
        (Finset.univ.filter fun x => P (serviceClass o x)) \ C.axisBooking := by
      ext x
      simp [remaining, and_comm]
    rw [eq, Finset.card_sdiff_of_subset sub, C.axis_card, E8Substrate.E8Values.D_eq]
  rw [count (fun i => i ≠ 2) (by decide), count (fun i => i ≠ 1) (by decide),
    count (fun i => i = 0) rfl]
  rcases hs with rfl | rfl <;> decide +kernel

open ParticleAction.CompanionHeavyFlip ParticleAction.Transfer.FirstTransfer
  ParticleAction.Transfer.ExchangeConventions ParticleAction.ControlledGluedRegister

/-- Route the active bank using the companion already carried by the packet.
Probe the three class positions on the input. Only the selected shift is
applied. This is a possible endpoint map, with no time or price assigned. -/
def activeRelay (p : ParticleAction.CompanionHeavyFlip.State) :=
  if ready true p || ready true (shiftBoth p) || ready true (shiftBoth (shiftBoth p))
  then shiftBoth p else p

/-- In the placed chart the active route takes 1 → 0 → 2 → 1. Every
static packet, including every sterile packet, is fixed. The companion
moves with the active packet and both signed indices survive. -/
theorem relay_pack (g : Fin 3) (c : Channels) (a k : Fin 8) :
    activeRelay (pack (indexTransport g) c a k) =
    pack (indexTransport (if active c then g-1 else g)) c a k := by
  have test : ∀ i : Fin 3, ∀ b : Bool,
      ((i = 0 ∧ b = true) ∨ (i-1 = 0 ∧ b = true)) ∨
        (i-1-1 = 0 ∧ b = true) ↔ b = true := by decide
  have step : ∀ i : Fin 3, indexTransport i - 1 = indexTransport (i-1) := by decide
  simp only [activeRelay, shift_pack, Bool.or_eq_true, ready_pack, test]
  cases active c <;> simp [step]

/-- At the third active endpoint the bare glued root with amplitude
index zero is also a sterile root in the clock chart. No function of
that root alone can realize the route while respecting the lock. -/
theorem relay_needs_tag (F : E8Action.GluedRegister.Wt × E8Action.GluedRegister.Wt →
    E8Action.GluedRegister.Wt × E8Action.GluedRegister.Wt)
    (hs : F (encode (indexTransport 0) (leptonR 0) 0) =
      encode (indexTransport 0) (leptonR 0) 0) :
    F (encode (indexTransport 2) (leptonL 0) 0) ≠ encode (indexTransport 1) (leptonL 0) 0 := by
  have h : encode (indexTransport 2) (leptonL 0) 0 =
      encode (indexTransport 0) (leptonR 0) 0 := by decide +kernel
  rw [h, hs]
  decide +kernel

/-- A complete turn restores the packet. Even arbitrary complex scalar
transmissions per directed edge have the same product at every starting
point. The relay cannot by itself select a generation-dependent full-turn
price. It does not force a particular transmission on any edge. -/
theorem relay_turn (g : Fin 3) (a k : Fin 8) (w : Fin 3 → ℂ) :
    let p := pack (indexTransport g) (leptonL 0) a k
    activeRelay (activeRelay (activeRelay p)) = p ∧
      w g * w (g-1) * w (g-1-1) = w 1 * w 0 * w 2 := by
  constructor
  · have h : ∀ i : Fin 3, i-1-1-1 = i := by decide
    simp only [relay_pack, show active (leptonL 0) = true from rfl, ↓reduceIte, h]
  · fin_cases g
    · change w 0 * w 2 * w 1 = _
      ring
    · rfl
    · change w 2 * w 1 * w 0 = _
      ring

/-- Exact matching of the internal lepton coordinate never claims a
residual vector address. In particular the third active coordinate is
the base sterile vector. The class-zero residuals counted by residual_reach
are off-axis. Using them would require a different carrier of the metadata. -/
theorem no_vector_claim {o : Choice} (C : VectorChart o) (s : Fin 2)
    (v : E8Constants.CarrierRepresentation.V) (hv : C.key (s,v) ∈ remaining C.axisBooking)
    (g : Fin 3) (b : Bool) (t : Fin 2) :
    E8Action.CarrierEvents.vector v ≠ channelCoordGen g (if b then leptonL t else leptonR t) := by
  have axis : ∀ u : E8Constants.CarrierRepresentation.V, ∀ i : Fin 3, ∀ a : Bool,
      ∀ j : Fin 2, E8Action.CarrierEvents.vector u =
        channelCoordGen i (if a then leptonL j else leptonR j) →
        E8Constants.CarrierRepresentation.onLepton u = true := by decide +kernel
  intro h
  exact (Finset.mem_sdiff.mp hv).2 ((C.booked s v).mpr (axis v g b t h))

/-- If the relay must commute with the per-tick internal drift on
the three active modes, its matrix is diagonal. Any generation transfer
therefore needs a clock difference carried elsewhere or a time-dependent
operation. This condition is stronger than whole-packet clock closure. -/
theorem drift_commutant (M : Matrix (Fin 3) (Fin 3) ℂ)
    (h : Commute M (Matrix.diagonal fun i => ZMod.stdAddChar
      (relativeSteps i : ZMod 43))) (i j : Fin 3) (hne : i ≠ j) : M i j = 0 := by
  have sep : ∀ a b : Fin 3, a ≠ b →
      (relativeSteps a : ZMod 43) ≠ (relativeSteps b : ZMod 43) := by
    decide +kernel
  have he := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℂ => A i j) h.eq
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at he
  by_contra hx
  rw [mul_comm _ (M i j)] at he
  exact sep j i hne.symm (ZMod.injective_stdAddChar (mul_left_cancel₀ hx he))

open ParticleAction.ChannelPlacement

/-- Read the retained companion on the same doubled internal chart as
the active label. The address is the second component of pack. -/
def companionReading (g : Fin 3) (k : Fin 8) : ZMod 43 :=
  clockReading (sector1Embed (d4FromEps
    (frame (wallClass (indexTransport g) false) k)))

/-- Only two directed index pairs can balance an internal shift.
Neither retains the signed index as relay_pack does. -/
theorem paired_matches : ∀ (g : Fin 3) (k l : Fin 8),
    (clockReading (channelE8Gen g (leptonL 0)) + companionReading g k =
     clockReading (channelE8Gen (g-1) (leptonL 0)) + companionReading (g-1) l ↔
     g = 2 ∧ ((k = 4 ∧ l = 1) ∨ (k = 6 ∧ l = 0))) := by
  decide +kernel

/-- Include arbitrary spacetime parts of the active root. At the
third-to-reference edge even the two internal matches disappear.
Use twice the root reading because the companion uses doubled coordinates.
This excludes a silent edge for this additive readout, without assuming
that a correction must be silent. -/
theorem whole_edge_separated :
    ∀ p ∈ packets 2 (leptonL 0), ∀ q ∈ packets 1 (leptonL 0), ∀ k l : Fin 8,
      2 * clockReading p + companionReading 2 k ≠
      2 * clockReading q + companionReading 1 l := by
  have hp : ∀ p ∈ packets 2 (leptonL 0), clockReading p ∈ ([-3,-4] : List (ZMod 43)) := by
    decide +kernel
  have hq : ∀ q ∈ packets 1 (leptonL 0), clockReading q ∈ ([-3,-2,-1] : List (ZMod 43)) := by
    decide +kernel
  have sep : ∀ x ∈ ([-3,-4] : List (ZMod 43)), ∀ y ∈ ([-3,-2,-1] : List (ZMod 43)),
      ∀ k l : Fin 8, 2*x + companionReading 2 k ≠ 2*y + companionReading 1 l := by
    decide +kernel
  exact fun p h q j => sep _ (hp p h) _ (hq q j)

open ParticleSubstrate.SilentFrame (U clockInternal)
open ParticleSubstrate.ClockSymmetry (internalProjection)
open E8Substrate.ClockPlane (cu)

/-- Read the three directed differences in the transported frame.
All use signed index 6, in classes 0, 2 and 1 in that order.
The last edge points back toward the reference. -/
theorem offset_carriers :
    channelE8Gen 0 (leptonL 0) - channelE8Gen 1 (leptonL 0) = U ∧
    channelE8Gen 2 (leptonL 0) - channelE8Gen 0 (leptonL 0) = clockInternal ∧
    sector1Embed (d4FromEps (frame 0 6)) = U ∧
    sector1Embed (d4FromEps (frame 2 6)) = clockInternal ∧
    sector1Embed (d4FromEps (frame 1 6)) = -(U + clockInternal) ∧
    clockReading clockInternal = -2 ∧ clockReading cu = 0 := by
  decide +kernel

/-- Direct matching uses one off-axis vector per sector for U. K has
no vector-class representative. This counts eligible addresses only. -/
theorem offset_service {o : Choice} (C : VectorChart o) (s : Fin 2) :
    (∃! v : E8Constants.CarrierRepresentation.V,
      E8Action.CarrierEvents.vector v = frame 0 6 ∧ C.key (s,v) ∈ remaining C.axisBooking) ∧
    (∀ v : E8Constants.CarrierRepresentation.V,
      sector1Embed (d4FromEps (E8Action.CarrierEvents.vector v)) ≠ clockInternal) := by
  have hv : ∃ v : E8Constants.CarrierRepresentation.V,
      E8Action.CarrierEvents.vector v = frame 0 6 ∧
      E8Constants.CarrierRepresentation.onLepton v = false := by decide +kernel
  obtain ⟨v,he,ha⟩ := hv
  refine ⟨⟨v, ⟨he, ?_⟩, fun w hw =>
    E8Action.CarrierEvents.vector_injective 0 (hw.1.trans he.symm)⟩, ?_⟩
  · simp [remaining, C.booked, ha]
  · decide +kernel

/-- A silent root has one of five doubled internal projections. Only
the positive clock root carries K with zero total clock reading. -/
theorem silent_inventory : ∀ x ∈ rootList, clockReading x = 0 →
    (internalProjection x ∈ ([0,U,-U,clockInternal,-clockInternal] : List E8Action.ClockRing.V)) ∧
    (internalProjection x = clockInternal ↔ x = cu) := by
  decide +kernel

/-- On the additive silent-root reading the third offset costs at
least two moves. At length two the clock root is compulsory, in
either order with a U move. No identification with a through pass. -/
theorem silent_minimum {x y : E8Action.ClockRing.V}
    (hx : x ∈ rootList) (tx : clockReading x = 0)
    (hy : y ∈ rootList) (ty : clockReading y = 0) :
    internalProjection x ≠ U + clockInternal ∧
    (internalProjection x + internalProjection y = U + clockInternal ↔
      (internalProjection x = U ∧ y = cu) ∨ (x = cu ∧ internalProjection y = U)) := by
  have table : ∀ a ∈ ([0,U,-U,clockInternal,-clockInternal] : List E8Action.ClockRing.V),
      ∀ b ∈ ([0,U,-U,clockInternal,-clockInternal] : List E8Action.ClockRing.V),
      a ≠ U + clockInternal ∧ (a + b = U + clockInternal ↔
        (a = U ∧ b = clockInternal) ∨ (a = clockInternal ∧ b = U)) := by decide +kernel
  obtain ⟨ax,bx⟩ := silent_inventory x hx tx
  obtain ⟨ay,by'⟩ := silent_inventory y hy ty
  rw [← bx, ← by']
  exact table _ ax _ ay

/-- The transported index also has a charged address on the static
chart. Equality of coordinates gives no right to use that service
and does not make the neutral record a charged particle. -/
theorem charged_address : ∀ g : Fin 3,
    frame g 6 = channelCoordGen g (.inr (.inl (2,1))) := by
  decide +kernel

/-- The silent lower bounds are attained on actual active packet roots.
From the all-in-phase reference packet each of the four U moves lands
on a clock packet, then cu lands on a third packet. These are endpoints
in the active chart, without a dynamical transition through νR. -/
theorem silent_paths :
    cu ∈ rootList ∧ internalProjection cu = clockInternal ∧
    ∃ p ∈ packets 1 (leptonL 0), inPhaseFrom 1 0 p = 4 ∧
      ∀ x ∈ hopsFrom 1 0 p, clockReading x = 0 ∧ internalProjection x = U ∧
        p + x ∈ packets 0 (leptonL 0) ∧ p + x + cu ∈ packets 2 (leptonL 0) := by
  decide +kernel

/-- Dropping silence permits a single root between the reference and
third charts. Thus one cannot infer the event count from the internal
offset alone. The start here need not be the all-in-phase packet. -/
theorem direct_moving_path :
    ∃ p ∈ packets 1 (leptonL 0), ∃ x ∈ hopRoots 2 0,
      clockReading (-x) ≠ 0 ∧ internalProjection (-x) = U + clockInternal ∧
        p + (-x) ∈ packets 2 (leptonL 0) := by
  decide +kernel

open ParticleSubstrate.SectorPillars ParticleAction.NodeBoundary

/-- The active neutral role is true in CarrierChannels, whereas the
second Sites wall is false in GenerationIndex. The embedding performs
the conversion. For every key and spin, reference-wall coupling of this
channel is exactly the vacuum-lock screen, not a consequence of its key. -/
theorem neutral_wall_iff (r : Fin 2 → ℂ) (hr : r ≠ 0)
    (g : E8Substrate.Generation) (w : Bool) (spin : Fin 2) :
    let p : Candidate := ⟨leptonL 0, g, w⟩
    Couples r (ParticleSubstrate.GenerationIndex.wall (embedding (p, spin)).1.1) ↔
      Locked p := by
  dsimp only
  rw [couples_iff r hr]
  cases w <;> simp [embedding, ParticleSubstrate.SectorPillars.site,
    ParticleSubstrate.GenerationIndex.wall, refWall, Locked, leptonL, E8Constants.CarrierChannels.wall]

/-- Being on a coupled wall does not remove a transfer leg. The class
of the K displacement starts on that very wall and exits the cycle.
This concerns the transfer path, not the incident load of a read. -/
theorem coupled_promotion (r : Fin 2 → ℂ) (hr : r ≠ 0) :
    Couples r (classWall 2) ∧ endsInside 2 = false ∧ legs 2 = 1 :=
  ⟨(startsInside_iff_couples r hr 2).mp class_two_starts_inside.1,
    by decide, legs_values.2.1⟩

open E8Constants.ReferenceDirections.DoubletChart

/-- The unconditional coupling swap in ClockSites.gauge_stream_repair
restores the same live field for all incoming doublets. A read of that
field alone cannot retain the different neutral offsets. The incoming
information survives on the outgoing stream (RecordSupply.disturbance_exported). -/
theorem repaired_live_cannot_read (incoming : Fin 3 → Doublet) (read : Doublet → ℤ) :
    ¬ ∀ g, read (E8Constants.GaugeWalkBudget.liveOf
      (E8Constants.GaugeWalkBudget.run (E8Action.GaugeRecordEmbedding.embedding *ᵥ
        E8Constants.GaugeWalkBudget.packet (incoming g) referenceDoublet))) = relativeSteps g := by
  intro h
  simp only [E8Constants.GaugeWalkBudget.run_embedded,
    E8Constants.GaugeWalkBudget.liveOf_embedded] at h
  have he := (h 0).symm.trans (h 2)
  rw [relative_steps.2.1, relative_steps.2.2] at he
  norm_num at he

end ParticleAction.NeutralCarriers
