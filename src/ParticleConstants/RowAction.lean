import E8Action.WeakField
import E8Action.MainTheorem
import ParticleConstants.RowRecord

/-! The charged-row action uses the canonical mode booking. The phase ledger
and the priced comparison are different readings of the same local run. -/
noncomputable section
namespace ParticleConstants.RowAction
open E8Action E8Action.Execution E8Action.Execution.MovingRecord
open E8Substrate ParticleConstants.RowTemplate ParticleConstants.RowRecord
open PersistenceMechanics.PillarNecessity

/-- The electron example, with no normalization convention hidden in the toll. -/
theorem electron_booking (ε : ℝ) (T : ℕ) (c : ℝ) :
    ModeRecord.recordBooking (recordGenerator ε (leptonRowValue .e))
      (lightMode ε (leptonRowValue .e)) (lightEnergy ε (leptonRowValue .e))
      ClockScale.recordTick.electronUnits T c =
    c * T * Real.sin (Real.sqrt (ε^2 + 1) * ClockScale.recordTick.electronUnits / 2)^2 *
      CommonResponse.nsq (lightMode ε 1) := by
  rw [electron_row, ModeRecord.recordBooking_eq, ModeRecord.mode_flag_value _ _ _ _ (light_mode ε 1),
    ModeRecord.flag_eq_sin_sq]
  simp only [lightEnergy, one_pow]
  ring

/-- Capacity is exactly a kinetic budget. The whole six-pillar test is
equivalent to this one inequality inside the coherent moving family. -/
theorem shell (q : LightParams) :
    let r := (q.record ClockScale.recordTick.electronUnits ClockScale.recordTick.positive).model
    (Capacity r ∧ Margin r ∧ Map r ∧ Protocol r ∧ Toll r ∧ Governor r) ↔
      q.ε^2 ≤ (Real.pi * (E8Values.Delta : ℝ))^2 - q.m^2 := by
  have hb : 0 ≤ Real.pi * (E8Values.Delta : ℝ) := by positivity
  constructor
  · intro h
    have fit : lightEnergy q.ε q.m * ClockScale.recordTick.electronUnits ≤ Real.pi := h.1
    exact le_sub_iff_add_le.mpr (Real.sqrt_le_iff.mp (ModeRecord.single_line_iff.mp fit)).2
  · intro h
    exact lightRecord_six_pillars _ _ q.hε q.hm _ ClockScale.recordTick.positive
      (ModeRecord.single_line_iff.mpr (Real.sqrt_le_iff.mpr ⟨hb, le_sub_iff_add_le.mp h⟩))

/-- Kinetic excess above the positive rest row is fixed by the mode.
No small-momentum expansion or velocity interpretation is required. -/
theorem kinetic_excess (ε m : ℝ) (hm : 0 < m) :
    lightEnergy ε m - m = ε^2 / (lightEnergy ε m + m) := by
  have hp := lightEnergy_pos ε m hm.ne'
  rw [eq_div_iff (by positivity : lightEnergy ε m + m ≠ 0)]
  nlinarith [lightEnergy_sq ε m]

/-- Fixed motion and principal phases make the normalized comparison
response identify the mass square, without choosing a sign. -/
theorem identify_mass_sq (ε m n τ : ℝ) (ht : 0 < τ)
    (hm : lightEnergy ε m * τ ≤ Real.pi) (hn : lightEnergy ε n * τ ≤ Real.pi)
    (same : Real.sin (lightEnergy ε m * τ / 2)^2 =
      Real.sin (lightEnergy ε n * τ / 2)^2) : m^2 = n^2 := by
  have inj := (ModeRecord.principal_range Real.pi Real.pi_pos.le).mpr le_rfl
  have eq := inj (show lightEnergy ε m * τ ∈ Set.Icc 0 Real.pi from
    ⟨mul_nonneg (Real.sqrt_nonneg _) ht.le, hm⟩)
    (show lightEnergy ε n * τ ∈ Set.Icc 0 Real.pi from
    ⟨mul_nonneg (Real.sqrt_nonneg _) ht.le, hn⟩) same
  have e := congrArg (fun x : ℝ => x^2) (mul_right_cancel₀ ht.ne' eq)
  simpa only [lightEnergy_sq, add_right_inj] using e

/-- The additive rule concerns separate line bookings and funded overhead.
The whole is never charged again. Includes the five and 26 line models. -/
theorem line_action {k : ℕ} (q : Fin k → LightParams) (τ : ℝ) (T : ℕ) (c overhead : ℝ) :
    ModeRecord.compositeBooking (fun i => recordGenerator (q i).ε (q i).m)
      (fun i => lightMode (q i).ε (q i).m) (fun i => lightEnergy (q i).ε (q i).m)
      τ T c overhead =
    c * T * (∑ i, Real.sin (lightEnergy (q i).ε (q i).m * τ / 2)^2 *
      CommonResponse.nsq (lightMode (q i).ε (q i).m)) + T * overhead := by
  rw [ModeRecord.compositeBooking_eq]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  rw [ModeRecord.mode_flag_value _ _ _ _ (light_mode _ _), ModeRecord.flag_eq_sin_sq]
  ring

open Matrix E8Action.CommonResponse E8Action.HermitianTransport in
/-- On any normalized occupied eigenmode with this dispersion, the
quadratic coefficient is fixed, regardless of the generator off the mode. -/
theorem kinetic_response {ι : Type} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (h : H.IsHermitian) (v : ι → ℂ) (hv : nsq v = 1)
    (ε m t : ℝ) (mode : H *ᵥ v = (lightEnergy ε m : ℂ) • v) (ht : |t| ≤ radius h) :
    |4 * stateFlag (transport h t) v - t^2 * (ε^2 + m^2)| ≤ coefficient h v * t^4 := by
  have e := (E8Action.Main.hermitian_action_response h v hv t ht).2.2.2.2
  rw [mode, ModeRecord.nsq_smul, Complex.normSq_ofReal, hv, mul_one, ← pow_two,
    lightEnergy_sq] at e
  unfold stateFlag
  rw [show ∀ x : ℝ, 4 * (x / 4) = x from fun x => by ring]
  exact e

/-- Even at the same nonzero motion there is an interval of admissible
mass parameters. This is a non-selection result, not a neutral row. -/
theorem mass_family (m : ℝ) (hm : 0 < m) (hu : m ≤ 1) :
    let q : LightParams := ⟨1,m,one_ne_zero,hm.ne'⟩
    let r := (q.record ClockScale.recordTick.electronUnits ClockScale.recordTick.positive).model
    Capacity r ∧ Margin r ∧ Map r ∧ Protocol r ∧ Toll r ∧ Governor r := by
  apply (shell ⟨1,m,one_ne_zero,hm.ne'⟩).mpr
  change (1 : ℝ)^2 ≤ (Real.pi * (E8Values.Delta : ℝ))^2 - m^2
  rw [E8Values.Delta_eq]
  push_cast
  nlinarith [Real.pi_gt_three]

/-- Apply the same availability functional to the actual line ledger.
This is remaining capacity. A spacetime interpretation needs a clock law. -/
theorem occupied_fraction (q : LightParams) :
    let r := (q.record ClockScale.recordTick.electronUnits ClockScale.recordTick.positive).model
    WeakField.clockSpeed r.intake r.demand =
      1 - lightEnergy q.ε q.m / (Real.pi * (E8Values.Delta : ℝ)) := by
  change (Real.pi - lightEnergy q.ε q.m * (1 / (E8Values.Delta : ℝ))) / Real.pi = _
  rw [sub_div, div_self Real.pi_ne_zero]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- At fixed rest mass this availability strictly decreases with squared
motion, even when the node service calendar is unchanged. -/
theorem occupied_order (p q : LightParams) (hm : p.m = q.m) (he : p.ε^2 < q.ε^2) :
    let a := (p.record ClockScale.recordTick.electronUnits ClockScale.recordTick.positive).model
    let b := (q.record ClockScale.recordTick.electronUnits ClockScale.recordTick.positive).model
    WeakField.clockSpeed b.intake b.demand < WeakField.clockSpeed a.intake a.demand := by
  have h : lightEnergy p.ε p.m < lightEnergy q.ε q.m := by
    unfold lightEnergy
    rw [hm]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  change (Real.pi - lightEnergy q.ε q.m * ClockScale.recordTick.electronUnits) / Real.pi <
    (Real.pi - lightEnergy p.ε p.m * ClockScale.recordTick.electronUnits) / Real.pi
  exact div_lt_div_of_pos_right (sub_lt_sub_left
    (mul_lt_mul_of_pos_right h ClockScale.recordTick.positive) _) Real.pi_pos

end ParticleConstants.RowAction
