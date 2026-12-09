import PMConstants.ProgramClasses
import PMElementaryParticles.SharedUnits
import PMElementaryParticles.PhysicalUnits
import PMElementaryParticles.EPLabelGen

/-!
# Public EP exports

This module exports these names, and defines no new physical reading.

* SharedUnits: `me`, `hbarc`, `pi_b`, `a_b`, `g_b`, `fermiME_pos`, `fermiME_tight`.
* PhysicalUnits: `electronTime`, `electronTime_pos`, `electronTime_tight`.
* ProgramClasses: `classOf`, `visibleClasses`, `visibleClasses_card`, `visibleChannels`,
  `visible_channels_card`, `invisible_iff`.
* Generation type and cardinality: `PMSubstrate.Generation`.

Lepton masses come from `PMFermionConstants.Values` (the Tier Ladder rows). Lepton decays are
rebuilt there (FC TODO, Decays).
-/

namespace PMElementaryParticles.Values

export PMElementaryParticles.SharedUnits
  (me hbarc pi_b a_b g_b fermiME_pos fermiME_tight)
export PMElementaryParticles.PhysicalUnits (electronTime electronTime_pos electronTime_tight)

/-! ## Classes -/

export PMConstants.ProgramClasses
  (classOf visibleClasses visibleClasses_card visibleChannels visible_channels_card invisible_iff)

end PMElementaryParticles.Values
