import E8Constants.ProgramClasses
import ParticleAction.SharedUnits
import ParticleAction.PhysicalUnits
import ParticleAction.EPLabelGen

/-!
# Public ParticleAction exports

This module exports these names, and defines no new physical reading.

* SharedUnits: `me`, `hbarc`, `pi_b`, `a_b`, `Impedance.geometricIndex_bounds`, `fermiME_pos`, `fermiME_tight`.
* PhysicalUnits: `electronTime`, `electronTime_pos`, `electronTime_tight`.
* ProgramClasses: `classOf`, `visibleClasses`, `visibleClasses_card`, `visibleChannels`,
  `visible_channels_card`, `invisible_iff`.
* Generation type and cardinality: `E8Substrate.Generation`.

Lepton masses come from `ParticleConstants.Values` (the Tier Ladder rows). Lepton decays are
rebuilt in ParticleTransitions.
-/

namespace ParticleAction.Values

export ParticleAction.SharedUnits
  (me hbarc pi_b a_b fermiME_pos fermiME_tight)
export ParticleAction.PhysicalUnits (electronTime electronTime_pos electronTime_tight)

/-! ## Classes -/

export E8Constants.ProgramClasses
  (classOf visibleClasses visibleClasses_card visibleChannels visible_channels_card invisible_iff)

end ParticleAction.Values
