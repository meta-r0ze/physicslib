import HadronSubstrate.AxialCount
import HadronSubstrate.ColourNames
import HadronSubstrate.EqualParts
import HadronSubstrate.CausalCone
import HadronSubstrate.ChannelShares
import HadronSubstrate.Composite
import HadronSubstrate.Occupancy
import HadronSubstrate.SingletReference
import HadronSubstrate.SpinFlavor
import HadronSubstrate.StrangeCarrier
import HadronSubstrate.TollGovernor
import HadronSubstrate.Units
import HadronSubstrate.ColourReturns

/-! # HadronSubstrate

What a hadron is, before any price: a composite as a list of ParticleAction catalogue objects
(`Composite`), the nucleon systems assembled on the colour axes in the same module, the minimum room a
persistent configuration holds (`Occupancy`), the one-cycle causal cone (`CausalCone`), and the
finite counts the composite reads: one line and cell (`Units`), spin-flavour and axial counts,
channel shares, the strange carrier's direction register, the singlet reference and the
boundary-event weights (`TollGovernor`). -/
