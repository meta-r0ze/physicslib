import ParticleSubstrate.RootPropagator
import E8Action.RayPersistence
import E8Substrate.NetCost
import PersistenceMechanics.MinimumMargin
import ParticleSubstrate.FixedWalk
import ParticleSubstrate.RootTick
import E8Action.Execution.MovingRecord
import PersistenceMechanics.ReversibleEncoding
import ParticleSubstrate.VertexTicks
import ParticleSubstrate.LineCount
import ParticleSubstrate.SpinRootFamily
import ParticleSubstrate.SectorToll
import PersistenceMechanics.EventCount

/-!
# Record cost and sampling on the aligned walk

The instruction word and the service alphabet support different trials.
The vacuum vertex price belongs to E8Substrate.
-/
noncomputable section
namespace ParticleSubstrate.RefreshCost
open Finset AlignedRootWalk SubstrateSchedule PersistenceMechanics
open E8Substrate E8Substrate.E8Values EventCount

/-- The weaker clock symmetry alone gives three orbit prices.
Both the ordered root total and the coin charge are independent
of the traffic convention. Uniform pricing is a special case. -/
theorem orbit_bill (w : Root → ℝ) (coin : ℝ)
    (inv : ∀ g r, w (rootAction g r) = w r) :
    (order.map w).sum + coin =
      6*w (seed 0) + 6*w (seed 1) + 12*w (seed 2) + coin := by
  have he : w = (fun r => w (seed (rootKind r))) := by
    funext r
    obtain ⟨g,hg⟩ := orbit_hit r
    exact (congrArg w hg.symm).trans (inv g _)
  conv_lhs => rw [he]
  exact congrArg (· + coin) (SpinRootFamily.rate_sum (fun i => w (seed i)))

/-- The 25 booked occurrences cannot replace the 32 leg labels:
any set closed under refresh reversal has even cardinality. -/
theorem word_not_closed (W : Finset Service) (hw : W.card = 25) :
    ∃ s ∈ W, VertexTicks.flipAddr s ∉ W := by
  by_contra! h
  have he : (W.filter fun s => s.2.1 ≠ 0) =
      (W.filter fun s => s.2.1 = 0).image VertexTicks.flipAddr := by
    ext ⟨a,i,k⟩
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨hs,hi⟩
      have hi' : i ≠ 0 := hi
      fin_cases i
      · contradiction
      · exact ⟨_,mem_filter.mpr ⟨h _ hs,rfl⟩,rfl⟩
    · rintro ⟨⟨b,j,l⟩,hx,hx'⟩
      obtain ⟨hm,hj⟩ := mem_filter.mp hx
      change j = 0 at hj
      subst j
      rw [← hx']
      exact ⟨h _ hm,by change (1 : Fin 2) ≠ 0; decide⟩
  have hi : Function.Injective VertexTicks.flipAddr := by
    have hh : Function.Involutive VertexTicks.flipAddr := by
      rintro ⟨s,i,c⟩
      simp [VertexTicks.flipAddr]
    exact hh.injective
  have hsum := card_filter_add_card_filter_not (s := W) (fun s => s.2.1 = 0)
  rw [he,card_image_of_injective _ hi] at hsum
  omega

/-- Testing the node-leg interpretation requires a calibrated current
for each direction. With that extra condition the sum prices 24
through trials, distinct from a single vertex keeping trial. -/
theorem calibrated_roots (w : Root → ℝ)
    (h : ∀ r nL nR, HandoffAdmittance.leftOutflow (w r) nL nR - nL =
      causalCoupling * (nR-nL)) :
    (order.map w).sum = 24 * causalCoupling := by
  have he : w = fun _ => causalCoupling := funext fun r =>
    (SectorToll.calibrated_leg_price _ (h r)).1
  rw [he]
  exact (SpinRootFamily.rate_sum (fun _ => causalCoupling)).trans (by ring)

/-- A root step starting in the nonzero reference class stays
eligible for the direct route. In every root orbit this is a
counterexample to inferring a mandatory node leg from the hop label. -/
theorem direct_at_reference (k : Glue) (hk : k ≠ 0) (r : Root) :
    E8Transfer.ReferenceRouting.Direct k (k + E8Action.ClockAlignment.glueKey r.val) := by
  rw [LineCount.update_preserves_key]
  exact (SectorToll.reference_routing k k hk hk).mpr rfl

private theorem root_count : Fintype.card Root = 24 := by
    rw [← card_univ, show (univ : Finset Root) = order.toFinset by
      ext r; simp [order_complete.2.2 r], List.toFinset_card_of_nodup order_complete.2.1,
      order_complete.1]

/-- Sampling uniformly before or after forgetting the auxiliary
label changes the silent frequency. Both events respect the clock.
Closure on a specified alphabet cannot choose the trial alphabet. -/
theorem silent_trials :
    (∀ g r, rootKind (rootAction g r) = rootKind r) ∧
    prob (univ.filter fun r : Root => rootKind r = 2) = 1/2 ∧
    prob ({2} : Finset (Fin 3)) = 1/3 := by
  refine ⟨root_kind_invariant, ?_, by norm_num [prob]⟩
  rw [prob, root_kind_counts, root_count]
  change (↑(12 : ℕ) : ℝ) / ↑(24 : ℕ) = _
  norm_num

/-- Uniform offers on the smallest rectangular direction register
leave one third invalid. Sampling the ordered roots instead never
offers an invalid code. Spare codes alone imply no repair charge. -/
theorem code_occupancy (aux : Root → Fin 12)
    (h : Function.Injective (ReversibleEncoding.encode rootKind aux)) :
    prob (univ.image (ReversibleEncoding.encode rootKind aux)) = 2/3 := by
  rw [prob, card_image_of_injective _ h, card_univ, root_count]
  norm_num [Fintype.card_prod]

open Matrix E8Action E8Action.ConcreteFermion E8Action.Execution
open PersistenceMechanics.PillarNecessity PersistenceMechanics.UnitaryPillars
open FixedWalk MovingRecord ModeRecord ClockScale

/-- The reflection-even spin slice of the two identical Wilson walls.
The two independent coordinates are the first and third left spins. -/
def evenSpin (u : Fin 2 → ℂ) : Sites → ℂ :=
  Sum.elim ![u 0, 0, u 1, 0] ![u 1, 0, u 0, 0]

/-- On this slice the root Hamiltonian is the existing two-component
generator with the common half shift removed. The shift cancels from
relative phase, but must be removed before pricing the mode. -/
theorem rest_slice (m : ℝ) (u : Fin 2 → ℂ) :
    WilsonRoots.hamiltonian fixedRates m 0 *ᵥ evenSpin u =
      evenSpin (recordGenerator (1/2) (fixedWilsonPoint - m) *ᵥ u -
        (1/2 : ℂ) • u) := by
  rw [WilsonRoots.hamiltonian_rest]
  ext x
  rcases x with i | i <;> fin_cases i <;>
    simp [evenSpin, fixedWilsonPoint, recordGenerator, generator, DomainWallSpectrum.H,
      beta, gamma, DomainWallSpectrum.hop, DomainWallSpectrum.back,
      DomainWallSpectrum.plus, DomainWallSpectrum.minus, fromBlocks,
      Matrix.mulVec, Matrix.vecMul, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two, Fintype.sum_sum_type,
      Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.sub_apply] <;> ring_nf

/-- The light branch actually attained by the fixed-rate aligned walk. -/
theorem aligned_light (m : ℝ) :
    let d := fixedWilsonPoint - m
    WilsonRoots.hamiltonian fixedRates m 0 *ᵥ evenSpin (lightMode (1/2) d) =
      (DetuningGap.lightGap d : ℂ) • evenSpin (lightMode (1/2) d) := by
  intro d
  have h : lightEnergy (1/2) d - 1/2 = DetuningGap.lightGap d := by
    unfold lightEnergy DetuningGap.lightGap
    rw [show (1/2 : ℝ)^2 + d^2 = d^2 + 1/4 by ring]
  rw [rest_slice, light_mode, ← sub_smul, ← h]
  push_cast
  ext x
  rcases x with i | i <;> fin_cases i <;> simp [evenSpin,d]

/-- At resonance the gap vanishes and the positive-demand record
does not apply. Away from it the same detuning gives both occupancy
and coherent exchange on the centred slice. -/
theorem aligned_record (m : ℝ) (hd : fixedWilsonPoint - m ≠ 0)
    (hline : DetuningGap.lightGap (fixedWilsonPoint - m) ≤ Real.pi * (Delta : ℝ)) :
    let d := fixedWilsonPoint - m
    let v := evenSpin (lightMode (1/2) d)
    let p := movingProtocol (1/2) d (lightEnergy (1/2) d) (by norm_num)
      (lightMode (1/2) d) (lightMode_both _ _ hd)
    ∃ (hn : 0 < CommonResponse.nsq v)
      (ht : 0 < DetuningGap.lightGap d * recordTick.electronUnits),
      let M := (modeRecord (WilsonRoots.hamiltonian fixedRates m 0) v
        (DetuningGap.lightGap d) (aligned_light m) hn p recordTick.electronUnits ht).model
      Capacity M ∧ Margin M ∧ Map M ∧ Protocol M ∧ Toll M ∧ Governor M := by
  intro d v p
  have hn : 0 < CommonResponse.nsq v := by
    rw [nsq_eq]
    apply lt_of_lt_of_le _ (single_le_sum (f := fun i => Complex.normSq (v i))
      (fun i _ => Complex.normSq_nonneg _) (mem_univ (Sum.inl 0)))
    exact Complex.normSq_pos.mpr (lightMode_both (1/2) d hd).1
  have he : 0 < DetuningGap.lightGap d := by
    refine (DetuningGap.gap_le d).1.lt_of_ne ?_
    intro hz
    have h := DetuningGap.gap_relation d
    rw [← hz, zero_mul] at h
    exact hd (sq_eq_zero_iff.mp h.symm)
  have ht := mul_pos he recordTick.positive
  exact ⟨hn, ht, modeRecord_six_pillars _ _ _ (aligned_light m) hn p
    (movingProtocol_coherent _ _ _ _ _ _ hd) _ ht (single_line_iff.mpr hline)⟩

/-- One visit per record tick. The gross floor and the response-weighted
booking are two readings of the same visits. The drift is the demand,
so adding it again as Map maintenance would double count it. -/
theorem refresh_readings (m : ℝ) (k : Fin 3 → ℝ) (v : Sites → ℂ) (E : ℝ)
    (hv : WilsonRoots.hamiltonian fixedRates m k *ᵥ v = (E : ℂ) • v)
    (hn : 0 < CommonResponse.nsq v) (p : UnitaryProtocol) (hE : 0 < E) :
    let τ := recordTick.electronUnits
    let H := WilsonRoots.hamiltonian fixedRates m k
    let M := (modeRecord H v E hv hn p τ (mul_pos hE recordTick.positive)).model
    OccupancyCost.massEvents M.intake = Real.pi * (Delta : ℝ) ∧
    OccupancyCost.massEvents M.demand = E ∧
    (M.trace Delta).reserve = Real.pi * (Delta : ℝ) - E ∧
    M.drift = M.demand ∧ M.mapGain = 1 ∧
    M.viable = Set.Ioo (-1/2) (1/2) ∧ (M.trace Delta).position = 0 ∧
    M.protocol = p ∧ (M.trace Delta).feedback = 1 ∧ M.gain = 1 ∧
    (Delta : ℝ) * M.tollFloor = Delta ∧
    recordBooking H v E τ Delta (OccupancyCost.cost {events := 1}) =
      (Delta : ℝ) * Real.sin (E * τ / 2)^2 * CommonResponse.nsq v := by
  intro τ H M
  have he := ((tick_forced _ _ (τ := τ) hv hE.ne').2).mpr rfl
  have hd := he
  rw [OccupancyCost.massEvents_eq] at hd
  refine ⟨?_, he, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, mul_one _, ?_⟩
  · change OccupancyCost.massEvents Real.pi = _
    rw [OccupancyCost.massEvents_eq, mul_comm]
  · change (Delta : ℝ) * (Real.pi - E * τ) = _
    rw [mul_sub, hd, mul_comm]
  · rw [OccupancyCost.cost_oneEvent, recordBooking_eq, mode_flag_value H v E τ hv,
      flag_eq_sin_sq]
    ring


/-- Map can read the energy from Toll alone on one line, after
dividing out the occupied norm. No separate Map visit is needed
for this distinction. This compares modes even at different momenta. -/
theorem booking_identifies_energy (m : ℝ) (k : Fin 2 → Fin 3 → ℝ)
    (v : Fin 2 → Sites → ℂ) (E : Fin 2 → ℝ)
    (hv : ∀ i, WilsonRoots.hamiltonian fixedRates m (k i) *ᵥ v i = (E i : ℂ) • v i)
    (hn : ∀ i, 0 < CommonResponse.nsq (v i))
    (he : ∀ i, 0 ≤ E i) (hl : ∀ i, E i ≤ Real.pi * (Delta : ℝ)) :
    let τ := recordTick.electronUnits
    let bill := fun i => recordBooking (WilsonRoots.hamiltonian fixedRates m (k i))
      (v i) (E i) τ Delta 1 / CommonResponse.nsq (v i)
    bill 0 = bill 1 ↔ E 0 = E 1 := by
  intro τ bill
  have hb (i : Fin 2) : bill i = (Delta : ℝ) * Real.sin (E i * τ / 2)^2 := by
    dsimp only [bill]
    rw [recordBooking_eq, mode_flag_value _ _ _ _ (hv i), flag_eq_sin_sq]
    have h := (hn i).ne'
    field_simp
  have hD : (Delta : ℝ) ≠ 0 := by norm_num [Delta_eq]
  have ht (i : Fin 2) : E i * τ ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨mul_nonneg (he i) recordTick.positive.le, single_line_iff.mpr (hl i)⟩
  rw [hb, hb, mul_right_inj' hD]
  constructor
  · intro h
    exact mul_right_cancel₀ recordTick.positive.ne'
      ((principal_range _ Real.pi_pos.le).mpr le_rfl (ht 0) (ht 1) h)
  · intro h
    rw [h]


/-- A uniform Boolean corner test would remove seven of eight offers
from the zero-energy class at critical tuning. All seven still have
actual light states. This is a spectral filter, not loss of norm. -/
theorem corner_offers :
    let B := univ.filter fun b : Fin 3 → Bool => 1 ≤ WilsonRoots.cornerCount b
    B.card = 7 ∧ prob B = 7/8 ∧
    ∀ b ∈ B, 0 < DetuningGap.lightGap
      (WilsonRoots.scalar fixedRates (WilsonRoots.corner b) - fixedWilsonPoint) := by
  intro B
  have h : B.card = 7 := by decide +kernel
  refine ⟨h, ?_, fun b hb => fixed_doublers_gapped b (mem_filter.mp hb).2⟩
  rw [prob, h]
  norm_num [Fintype.card_fun]


/-- Under the scalar repair law at the mode model's unit gain, a
closed disturbance envelope fits the open site cell exactly below
half a site. Equality fails already at the first tick. -/
theorem site_envelope (W : ℝ) (hw : 0 ≤ W) :
    (∀ w : ℕ → ℝ, (∀ t, |w t| ≤ W) → ∀ t,
      MinimumMargin.response 1 w t ∈ Set.Ioo (-1/2 : ℝ) (1/2)) ↔ W < 1/2 := by
  constructor
  · intro h
    simpa [MinimumMargin.response] using
      (h (fun _ => W) (fun _ => (abs_of_nonneg hw).le) 1).2
  · intro h w hbound t
    cases t with
    | zero => norm_num [MinimumMargin.response]
    | succ t =>
      have ht := abs_lt.mp ((hbound t).trans_lt h)
      simp only [MinimumMargin.response, one_mul, sub_self, zero_add, Set.mem_Ioo]
      exact ⟨by linarith [ht.1], ht.2⟩


/-- A repair that factors through the mode booking cannot have even
one fresh axis error with the booking fixed. The reference's four
reserved comparisons still have their own support and zero read bill.
This says nothing about an independent reference repair. -/
theorem map_support {o : Choice} (C : VectorChart o) {X Y : Type}
    (booking : X → ℝ) (decode : ℝ → Y) :
    C.axisBooking.card = D ∧
    (∑ _x ∈ C.axisBooking, E8Constants.ReferenceEconomy.readCost true) = 0 ∧
    ¬ (∀ _i ∈ C.axisBooking, ∃ x y, decode (booking x) ≠ decode (booking y) ∧
      booking x = booking y) := by
  refine ⟨C.axis_card, C.reserved_bill, ?_⟩
  intro fresh
  have hp : 0 < C.axisBooking.card := by rw [C.axis_card]; decide
  obtain ⟨i, hi⟩ := card_pos.mp hp
  obtain ⟨x, y, hn, he⟩ := fresh i hi
  exact hn (congrArg decode he)


/-- Remove exchange on the centred Wilson slice while retaining
the two occupied coordinates. At the actual clock step their free
drives cannot return to the same ray. The test is independent of
which occupied vector is offered, including after free evolution. -/
theorem free_misses (u : Fin 2 → ℂ) (hu : u 0 ≠ 0 ∧ u 1 ≠ 0) :
    let ω : Fin 2 → ℝ := ![1/2, -1/2]
    ¬ ∃ c : ℂ, ∀ i, u i * Complex.exp (-((ω i * recordTick.electronUnits : ℝ) : ℂ) *
      Complex.I) = c * u i := by
  intro ω
  have hv : u ≠ 0 := fun h => hu.1 (congrFun h 0)
  have hb : ∀ i, u i ≠ 0 → -Real.pi ≤ ω i * recordTick.electronUnits ∧
      ω i * recordTick.electronUnits < Real.pi := by
    intro i _
    fin_cases i <;> norm_num [ω, recordTick, Delta_eq] <;> constructor <;>
      linarith [Real.pi_gt_three]
  rw [RayPersistence.one_tick_iff_of_band ω u hv _ recordTick.positive.ne' hb,
    RayPersistence.persists_iff_single_energy ω u hv]
  rintro ⟨e,h⟩
  have h' := (h 0 hu.1).trans (h 1 hu.2).symm
  norm_num [ω] at h'

/-- Protocol comparison in ray registrations. If every free offer
on B misses and the coupled mode returns, all of B is removed.
The credit is one per offered visit, not a fractional vacuum target.
The positive unit resource for the refresh itself is unchanged. -/
theorem locked_credit (B : Finset (Fin Delta)) :
    (NetCost.vacuumLedger B B).value = 0 ∧
    (Delta : ℝ) * (-prob B) = -(B.card : ℝ) := by
  constructor
  · rw [NetCost.vacuum_ledger_value B B (Finset.Subset.refl _), removal_subtracts _ _ (Finset.Subset.refl _),
      sub_self]
  · rw [prob, Fintype.card_fin]
    norm_num [Delta_eq]
    ring


/-- The serial candidate has one full rotation for each root and
one coin. RootTick.factor takes a half angle. Only its duration is
doubled. The split comparison rootTick_exp has a second pass. -/
def serialTick (m : ℝ) (k : Fin 3 → ℝ) (τ : ℝ) : Matrix Sites Sites ℂ :=
  (order.map (RootTick.factor fixedRates k (2 * τ))).prod *
    modeUpdate (WilsonRoots.onsite m) τ

theorem serial_unitary (m : ℝ) (k : Fin 3 → ℝ) (τ : ℝ) :
    serialTick m k τ ∈ unitary _ := by
  refine mul_mem ?_ (WallCoin.exp_unitary _ (RootPropagator.onsite_hermitian m) τ)
  refine list_prod_mem fun x hx => ?_
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
  exact RootPropagator.factor_unitary _ _ _ _

/-- Use E times identity only on the occupied ray. Agreement of the
iterated states (including the visit clock) transports the existing
record and every flag to the actual matrix, without a logarithm or
an approximation. This works for serialTick and the split rootTick. -/
theorem exact_orbit {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (v : ι → ℂ) (E τ : ℝ)
    (hv : U *ᵥ v = Complex.exp (((-(E * τ) : ℝ) : ℂ) * Complex.I) • v) :
    let H := (E : ℂ) • (1 : Matrix ι ι ℂ)
    let step := fun s : ℕ × (ι → ℂ) => (s.1 + 1, U *ᵥ s.2)
    ∀ t : ℕ, step^[t] (0,v) = (modeTick H τ)^[t] (0,v) ∧
      CommonResponse.stateFlag U (step^[t] (0,v)).2 =
        CommonResponse.stateFlag (modeUpdate H τ) (amplitude v E τ t) := by
  intro H step
  have hh : H *ᵥ v = (E : ℂ) • v := by simp [H, Matrix.smul_mulVec]
  have ha (t : ℕ) : U *ᵥ amplitude v E τ t =
      modeUpdate H τ *ᵥ amplitude v E τ t := by
    rw [amplitude, Matrix.mulVec_smul, Matrix.mulVec_smul, hv, modeUpdate_mode _ _ _ _ hh]
  have eq (t : ℕ) : step^[t] (0,v) = (modeTick H τ)^[t] (0,v) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        modeTick_iterate _ _ _ _ hh]
      exact Prod.ext rfl (ha t)
  intro t
  refine ⟨eq t, ?_⟩
  rw [eq, modeTick_iterate _ _ _ _ hh]
  simp only [CommonResponse.stateFlag, ha]

/-- An exact positive eigenphase on the serial tick. The energy
parameter E denotes phase divided by recordTick. A coherent Protocol
is supplied separately. The occupied tick need not preserve the
Hamiltonian's two-coordinate slice. -/
theorem serial_record (m : ℝ) (k : Fin 3 → ℝ) (v : Sites → ℂ) (E : ℝ)
    (hn : 0 < CommonResponse.nsq v) (he : 0 < E) (hl : E ≤ Real.pi * (Delta : ℝ))
    (p : UnitaryProtocol) (hp : p.Coherent)
    (hv : serialTick m k recordTick.electronUnits *ᵥ v =
      Complex.exp (((-(E * recordTick.electronUnits) : ℝ) : ℂ) * Complex.I) • v) :
    let τ := recordTick.electronUnits
    let U := serialTick m k τ
    let step := fun s : ℕ × (Sites → ℂ) => (s.1 + 1, U *ᵥ s.2)
    let M := RestExecution.model p (E * τ) (mul_pos he recordTick.positive)
    (∀ t : ℕ, M.trace t = modeRead v (E * τ) (step^[t] (0,v))) ∧
    (Capacity M ∧ Margin M ∧ Map M ∧ Protocol M ∧ Toll M ∧ Governor M) ∧
    CommonResponse.bookedCapacity (range Delta) (fun _ => 1)
      (fun t => CommonResponse.stateFlag U (step^[t] (0,v)).2) =
        (Delta : ℝ) * Real.sin (E * τ / 2)^2 * CommonResponse.nsq v := by
  intro τ U step M
  let H := (E : ℂ) • (1 : Matrix Sites Sites ℂ)
  have hh : H *ᵥ v = (E : ℂ) • v := by simp [H, Matrix.smul_mulVec]
  have ht := mul_pos he recordTick.positive
  have ho := exact_orbit U v E τ hv
  refine ⟨fun t => ?_, modeRecord_six_pillars H v E hh hn p hp τ ht
    (single_line_iff.mpr hl), ?_⟩
  · rw [(ho t).1]
    exact (modeRecord H v E hh hn p τ ht).reads_trace t
  · rw [show (fun t : ℕ => CommonResponse.stateFlag U (step^[t] (0,v)).2) =
        (fun t => CommonResponse.stateFlag (modeUpdate H τ) (amplitude v E τ t)) from
        funext fun t => (ho t).2]
    change recordBooking H v E τ Delta 1 = _
    rw [recordBooking_eq, mode_flag_value _ _ _ _ hh, flag_eq_sin_sq]
    ring

end ParticleSubstrate.RefreshCost
