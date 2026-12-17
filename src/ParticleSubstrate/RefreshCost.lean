import ParticleSubstrate.RootPropagator
import ParticleSubstrate.FixedWalk
import E8Action.Execution.MovingRecord

/-!
# The unit record on the aligned walk

The serial product acts exactly on its occupied eigenray. The Wilson
Hamiltonian supplies the continuum comparison.
-/
noncomputable section
namespace ParticleSubstrate.RefreshCost
open Finset AlignedRootWalk PersistenceMechanics
open E8Substrate E8Substrate.E8Values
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
