import ParticleConstants.RowRecord
import ParticleSubstrate.PhaseBilling

namespace ParticleConstants.RowRecord
open ParticleConstants.RowTemplate ParticleSubstrate.RefreshCost ParticleSubstrate.PhaseBilling
open Matrix E8Substrate E8Substrate.ClockScale E8Action E8Action.ConcreteFermion
open E8Action.Execution PersistenceMechanics.UnitaryPillars

/-- Bill the very orbit used by serial_unit_iff. The visit average is
the eigenphase. Its refresh sum is the unit row exactly at 1/Δ.
The serial eigenray and coherent protocol are the existing hypotheses. -/
theorem serial_priced_unit (m : ℝ) (v : Sites → ℂ) (E : ℝ)
    (hn : 0 < CommonResponse.nsq v) (he : 0 < E) (hl : E ≤ Real.pi * (E8Values.Delta : ℝ))
    (p : UnitaryProtocol) (hp : p.Coherent)
    (hv : serialTick m 0 recordTick.electronUnits *ᵥ v =
      Complex.exp (((-(E * recordTick.electronUnits) : ℝ) : ℂ) * Complex.I) • v) :
    let B := visits (E * recordTick.electronUnits) (mul_pos he recordTick.positive)
    (∑ i, B.price i) / (E8Values.Delta : ℝ) = E * recordTick.electronUnits ∧
      ((∑ i, B.price i) = leptonRowValue .e ↔
        E * recordTick.electronUnits = 1 / (E8Values.Delta : ℝ)) := by
  let τ := recordTick.electronUnits
  let step := fun s : ℕ × (Sites → ℂ) => (s.1 + 1, serialTick m 0 τ *ᵥ s.2)
  let R := fun t : ℕ => (ModeRecord.modeRead v (E * τ) (step^[t] (0,v))).reserve
  have hr (t : ℕ) : R t = (t : ℝ) * (Real.pi - E * τ) :=
    (congrArg (fun s => s.reserve) ((serial_record m 0 v E hn he hl p hp hv).1 t)).symm
  have h := priced_visits R _ (mul_pos he recordTick.positive) hr
  refine ⟨h.1, ?_⟩
  rw [h.2]
  exact (serial_unit_iff m v E hn he hl p hp hv).2.2.2

end ParticleConstants.RowRecord
