import ParticleAction.NeutralCarriers
import ParticleConstants.SectorMargin
import PersistenceMechanics.PillarNecessity
import ParticleConstants.RowTemplate

/-! # Neutral record pricing

ParticleAction.NeutralCarriers supplies the lock, internal offsets and routes.
E8Substrate.ClockScale.clock_character gives the one-turn character.
-/
noncomputable section
namespace ParticleConstants.NeutralRows
open ParticleAction.NeutralCarriers

/-- For an interface with no held tier, carry or saving, the canonical
row simply passes the provision through. No inference that P vanishes. -/
theorem unheld (P : ℝ) :
    RowTemplate.row ⟨0,false,false,false,0,0⟩ P = P := by
  simp [RowTemplate.row]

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

/-- Conditional assembly at one unit of elapsed time. A is the allocated
capacity in electron units before attenuation, C its transmitted fraction.
The principal tolerance is π radians. No claim allocation or route is
selected by this identity. -/
theorem linear_assembly (g : Fin 3) (A C : ℝ) :
    RowTemplate.row ⟨0,false,false,false,0,0⟩
      (SectorMargin.refreshCost 1 (C * A) (2 * Real.pi * |(relativeSteps g : ℝ)| / 43)
        Real.pi) = C * A * (2 * |(relativeSteps g : ℝ)| / 43) := by
  rw [unheld, SectorMargin.refresh_cost_eq]
  field_simp [Real.pi_ne_zero]

end ParticleConstants.NeutralRows
