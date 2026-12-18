import E8Substrate.Clock
import E8Substrate.ClockScale
import PersistenceMechanics.PillarNecessity
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import E8Action.HermitianTransport
import ParticleSubstrate.HandoffAdmittance
import ParticleAction.VacancyProjection
import E8Action.CommonResponse
import ParticleConstants.RowTemplate
import ParticleAction.WalkCharge
import ParticleAction.GappedGluedCrossing
import E8Action.MassCurrency
import E8Action.OtherWallStationary
import E8Action.NativeDetuning
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Matrix.Spectrum
import E8Action.RayPersistence

/-! Neutral endpoint selection. No provision is selected. -/
noncomputable section
namespace ParticleConstants.NeutralRows
open Matrix ParticleAction ParticleAction.ProtocolInventory ParticleConstants.MassHop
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

/-- One occupied wall can carry a persistent ray without exchange.
This says nothing about a two-wall Protocol or its admission. -/
theorem one_wall (ε : ℝ) :
    E8Action.RayPersistence.Persists ![ε,-ε] ![(1:ℂ),0] := by
  apply (E8Action.RayPersistence.persists_iff_single_energy _ _ ?_).2
  · refine ⟨ε, ?_⟩
    intro i
    fin_cases i <;> simp
  · intro h
    simpa using congrFun h 0

/-- With the partner restored even fixing the crossing leaves every
nonnegative Schur singular profile possible at the diagonal-flip interface. -/
theorem paired_profile (y : Fin 3 → ℂ) (hy : ∀ g, y g ≠ 0) (m : Fin 3 → ℝ) :
    let M := diagonal (fun g => (m g : ℂ) * y g) * E8Action.CompositeSchur.cycInv y *
      (diagonal (fun _ => (1:ℂ)))ᴴ
    M * Mᴴ = diagonal (fun g => (m g : ℂ)^2) := by
  dsimp only
  rw [GappedGluedCrossing.diagonal_neutral_gram]
  congr 1
  funext g
  simp [GappedGluedCrossing.neutralCycleWeight, hy, sq]

/-- For an interface with no held tier, carry or saving, the canonical
row simply passes the provision through. No inference that P vanishes. -/
theorem unheld (P : ℝ) :
    RowTemplate.row ⟨0,false,false,false,0,0⟩ P = P := by
  simp [RowTemplate.row]

open E8Action.CommonResponse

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

/-- Any finite schedule of comparisons on the unread endpoint costs
zero under state-flag billing. Prices and schedules may vary by family. -/
theorem gauge_bill {ι : Type} (visits : Finset ι) (price : ι → ℝ)
    (words : ι → List M) (z : ℂ)
    (hg : ∀ i, ∀ A ∈ words i, ∃ U V t,
      A = weak U * E8Constants.PacketGaugeActions.colour V * hypercharge t) :
    bookedCapacity visits price
      (fun i => stateFlag (words i).prod (Pi.single (leptonR 0) z)) = 0 := by
  rw [booked_capacity_eq]
  apply Finset.sum_eq_zero
  intro i _
  have h : (words i).prod *ᵥ Pi.single (leptonR 0) z = Pi.single (leptonR 0) z := by
    specialize hg i
    generalize words i = l at hg ⊢
    induction l with
    | nil => rw [List.prod_nil, Matrix.one_mulVec]
    | cons a l ih =>
      obtain ⟨U,V,t,rfl⟩ := hg a (by simp)
      rw [List.prod_cons, ← mulVec_mulVec, ih (fun A ha => hg A (by simp [ha]))]
      exact gauge_fixed U V t z
  simp [stateFlag, h, nsq]

open E8Action E8Action.LinkExpansion PersistenceMechanics.ReturnCoordination

/-- The locked sterile coordinate leaves the active comparison free.
Every flag in [0,1] occurs for a unitary diagonal transport with the
same lock. This is a test of the response law, not an assigned mass. -/
theorem locked_flag_range (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    ∃ U : Matrix (Fin 2) (Fin 2) ℂ, U ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) ∧
      (∀ ψ : Fin 2 → ℂ, (U *ᵥ ψ) 1 = ψ 1) ∧ stateFlag U (Pi.single 0 1) = q := by
  let θ := Real.arccos (1 - 2*q)
  let lam : Fin 2 → ℝ := ![θ,0]
  have hu := HermitianTransport.diagonal_unitary lam 1
  refine ⟨phaseDiag lam 1, hu, ?_, ?_⟩
  · intro ψ
    simp [phaseDiag, mulVec_diagonal, lam]
  · rw [basis_case _ hu, InterferenceReadout.flag_formula _ hu]
    have hc : Real.cos θ = 1 - 2*q :=
      Real.cos_arccos (by linarith [hq.2]) (by linarith [hq.1])
    simp [phaseDiag, lam, Complex.exp_ofReal_mul_I_re, hc]

/-- Kinematic return opportunities on the neutral sign. A shortest
round trip in the lattice does not itself unlock the right endpoint.
Only distinct non-refresh ticks survive Protocol coordination. -/
def neutralVisits (g : Fin 3) : List (Finset ℕ) :=
  (packets g (leptonL 0)).map fun p =>
    newEvents ((branchesC g (leptonL 0) (leptonR 0) p).map
      (bestReturnC g (leptonL 0) (leptonR 0) p)) 43

/-- Four third-generation packets need no additional attempt. The
others have a single attempt one tick before the refresh. -/
theorem third_visits : (neutralVisits 2).Perm
    [∅, ∅, ∅, ∅, {42}, {42}, {42}, {42}] := by
  decide +kernel

/-- A closing clock packet leaves a tick-zero attempt. The other
packets have the same early attempt as the third generation. -/
theorem clock_visits : (neutralVisits 0).Perm
    [{0}, {0}, {0}, {0}, {42}, {42}, {42}, {42}] := by
  decide +kernel

/-- A comparison of return *clock residues alone* with the maintained
origin cannot separate the two bills. This holds for every common
per-tick price (including attenuation), with no uniformity between
ticks. It asserts equality of multisets, not a packet distribution. -/
theorem clock_only_tie (price f : ℕ → ℝ) (h0 : f 0 = 0) :
    (List.map (fun S => bookedCapacity S price f) (neutralVisits 2)).Perm
      (List.map (fun S => bookedCapacity S price f) (neutralVisits 0)) := by
  let bill := fun S => bookedCapacity S price f
  have hz : bill {0} = bill ∅ := by simp [bill, booked_capacity_eq, h0]
  refine (third_visits.map bill).trans (List.Perm.trans ?_ (clock_visits.map bill).symm)
  simp only [List.map_cons, List.map_nil, hz]
  exact List.Perm.refl _

/-- Even allowing a positive tick-zero signal does not make the third
inventory more expensive. With a common service rule the entire excess
is on the clock side. This compares exhaustive bookings, not a mass
definition or a choice to average packet histories. -/
theorem clock_only_excess (price f : ℕ → ℝ) :
    let bill := fun S => bookedCapacity S price f
    ((neutralVisits 0).map bill).sum - ((neutralVisits 2).map bill).sum =
      4 * price 0 * f 0 := by
  intro bill
  rw [(clock_visits.map bill).sum_eq, (third_visits.map bill).sum_eq]
  simp [bill, booked_capacity_eq]
  ring

/-- One registered phase comparison, at supplied depth and capacity
share. DepthEvents counts compulsory layer handoffs, not branches,
labels or the two roots in the kinematic round trip. -/
theorem comparison_bill (T : ℝ →ₗ[ℝ] ℝ) (h1 : T 1 = 1) (n t : ℕ) (share θ : ℝ) :
    bookedCapacity {t}
      (fun _ => share * E8Constants.DepthEvents.crossProb (T (1 / E8Substrate.geometricIndex)) n)
      (fun _ => stateFlag (InterferenceReadout.phase θ) (fun _ => 1)) =
      share * E8Substrate.causalCoupling ^ n * ((1 - Real.cos θ) / 2) := by
  rw [booked_capacity_eq, Finset.sum_singleton, gauge_case,
    ParticleSubstrate.HandoffAdmittance.attenuation_from_admittance T h1]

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

open PersistenceMechanics.PillarNecessity

/-- Reading: a clock reading is an advance per tick. Apply the hop convention
of MassHop and the per-tick reference subtraction of MassCurrency.energy_events
to the active internal channel. Measure record error in turns, oriented along
the drift. The general form of RestExecution.map_gain_covers leaves tolerance
free. This concerns persistence of that record, independently of reference repair. -/
theorem neutral_map {E P : Type*} [NormedAddCommGroup E] [ProtocolReading P]
    (g : Fin 3) (m : Model E P) (hp : Persists m)
    (hd : m.drift = |(relativeSteps g : ℝ)| / 43) :
    0 < m.mapGain ∧ |(relativeSteps g : ℝ)| / 43 ≤ m.mapGain * m.recordBound :=
  ⟨map_necessary m hp, hd.symm.le.trans (drift_le_gain_bound m hp)⟩

open E8Substrate.ClockScale

/-- One positive turn per period is the clock reading. The period theorems
fix the step count and elapsed time. For a uniform lifted phase with this
winding the step angle is unique, and every signed representative gives
the standard character. Periodicity alone would also allow higher windings. -/
theorem clock_character (ω : ℝ)
    (oneTurn : (addOrderOf (1 : ZMod 43) : ℝ) * ω =
      2 * Real.pi * periodTime recordTick) (r : ℤ) :
    ω * r = 2 * Real.pi * r / 43 ∧
    Complex.exp (↑(ω * r) * Complex.I) = ZMod.stdAddChar (r : ZMod 43) := by
  have h : addOrderOf (1 : ZMod 43) = 43 :=
    E8Substrate.Clock.clock_period 43 (by decide)
  rw [h, recordTick_period, mul_one] at oneTurn
  norm_num at oneTurn
  have hw : ω = 2 * Real.pi / 43 := by linarith
  constructor
  · rw [hw]; ring
  · rw [hw, ZMod.stdAddChar_coe]
    push_cast
    congr 1
    ring

/-- The positive-drift model excludes zero by construction. At the reference
the relative phase vanishes, so the comparison itself costs zero at every
depth and share. This leaves the background maintenance bill untouched. -/
theorem reference_no_map_bill (T : ℝ →ₗ[ℝ] ℝ) (h1 : T 1 = 1) (n t : ℕ) (share ω : ℝ) :
    bookedCapacity {t}
      (fun _ => share * E8Constants.DepthEvents.crossProb (T (1 / E8Substrate.geometricIndex)) n)
      (fun _ => stateFlag (InterferenceReadout.phase (ω * relativeSteps 1)) (fun _ => 1)) = 0 := by
  rw [comparison_bill T h1]
  simp [relative_steps.1]

/-- Any subdivision of the active packet's capacity gives the same bill.
The index may refine a packet into branches or visits, with arbitrary weights.
All claims see the same internal channel before a hop. Even Closure's equal
split therefore cannot determine the total allocated to this generation. -/
theorem packet_bill {ι : Type*} [Fintype ι] (g : Fin 3)
    (p : ι → E8Action.ClockRing.V) (hp : ∀ i, p i ∈ packets g (leptonL 0))
    (w : ι → ℝ) (T : ℝ →ₗ[ℝ] ℝ) (h1 : T 1 = 1) (n t : ℕ) (ω : ℝ) :
    (∑ i, bookedCapacity {t}
      (fun _ => w i * E8Constants.DepthEvents.crossProb (T (1 / E8Substrate.geometricIndex)) n)
      (fun _ => stateFlag (InterferenceReadout.phase (ω * ((
        clockReading (ParticleSubstrate.ClockSymmetry.internalProjection (p i)) -
        clockReading (channelE8Gen 1 (leptonL 0))).valMinAbs : ℝ))) (fun _ => 1))) =
    (∑ i, w i) * E8Substrate.causalCoupling ^ n *
      ((1 - Real.cos (ω * relativeSteps g)) / 2) := by
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : ParticleSubstrate.ClockSymmetry.internalProjection (p i) =
      channelE8Gen g (leptonL 0) := of_decide_eq_true (List.mem_filter.mp (hp i)).2
  rw [hi]
  exact comparison_bill T h1 n t (w i) (ω * relativeSteps g)

/-- Test the reciprocal out-and-back reading of DepthEvents.one_way_from_loop.
If both legs consist solely of integer through layers at the common admittance,
equal transmission forces equal depth. An odd total would require something
else. The scheduled local swap is an exchange, not a compulsory through pass
(OpenReferenceFlow.exchange_reflects). -/
theorem reciprocal_depth (a b : ℕ)
    (h : E8Constants.DepthEvents.crossProb E8Substrate.causalCoupling a =
      E8Constants.DepthEvents.crossProb E8Substrate.causalCoupling b) :
    a = b ∧ Even (a + b) := by
  rw [E8Constants.DepthEvents.required_handoffs,
    E8Constants.DepthEvents.required_handoffs] at h
  obtain ⟨hp, hl⟩ := E8Substrate.causalCoupling_bounds
  have e := (pow_right_strictAnti₀ hp hl).injective h
  exact ⟨e, ⟨b, by rw [e]⟩⟩

end ParticleConstants.NeutralRows
