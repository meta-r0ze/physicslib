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
* EPSpine: `Program`, `programs_card`, `singlet_no_program`. Generation type/cardinality: PMSubstrate.Generation.
* EPLabelGen: `spine_generations`.

Lepton masses come from `PMFermionConstants.Values` (the Tier Ladder rows). Lepton decays are
rebuilt there (FC TODO, Decays).
-/

namespace PMElementaryParticles.Values

export PMElementaryParticles.SharedUnits
  (me hbarc pi_b a_b g_b fermiME_pos fermiME_tight)
export PMElementaryParticles.PhysicalUnits (electronTime electronTime_pos electronTime_tight)

/-! ## Program spine -/

export PMConstants.ProgramClasses
  (classOf visibleClasses visibleClasses_card visibleChannels visible_channels_card invisible_iff)
export PMElementaryParticles.EPSpine
  (Program programs_card singlet_no_program)
export PMElementaryParticles.EPLabelGen (spine_generations)

end PMElementaryParticles.Values
