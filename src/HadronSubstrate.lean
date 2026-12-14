import HadronConstants
import HadronSubstrate.Nucleon
import HadronSubstrate.Particle
import HadronSubstrate.ChannelClass
import HadronSubstrate.CompositeMasses
import HadronSubstrate.HadronRest
import HadronSubstrate.MagneticShare
import HadronSubstrate.SpinFlip
import HadronSubstrate.SpinFlavorMasses
import HadronSubstrate.MesonMasses
import HadronSubstrate.Occupancy
import HadronSubstrate.NucleonBase
import HadronSubstrate.NucleonInterface
import HadronSubstrate.NucleonLedger
import HadronSubstrate.MesonLines
import HadronSubstrate.Composite
import HadronSubstrate.HadronForm
import HadronSubstrate.ClosedHold
import HadronSubstrate.EventPassages
import HadronSubstrate.Values
import HadronSubstrate.ColemanGlashow

/-! # HadronSubstrate

The hadron level of the system tower: quark composites (the nucleons and the light mesons), their
mass ledgers (`CompositeMasses`, `MesonMasses`), composite states, occupancy and the nucleon
interface (`NucleonInterface`, a `PersistenceMechanics.Execution.CompositeExecution`). Built on
`ParticleAction` and `ParticleConstants`; hadron decays are in `HadronTransitions`.
-/
