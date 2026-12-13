import HadronConstants
import HadronsSubstrate.Nucleon
import HadronsSubstrate.Particle
import HadronsSubstrate.ChannelClass
import HadronsSubstrate.CompositeMasses
import HadronsSubstrate.HadronRest
import HadronsSubstrate.MagneticShare
import HadronsSubstrate.SpinFlip
import HadronsSubstrate.SpinFlavorMasses
import HadronsSubstrate.MesonMasses
import HadronsSubstrate.Occupancy
import HadronsSubstrate.NucleonBase
import HadronsSubstrate.NucleonInterface
import HadronsSubstrate.NucleonLedger
import HadronsSubstrate.MesonLines
import HadronsSubstrate.Composite
import HadronsSubstrate.HadronForm
import HadronsSubstrate.ClosedHold
import HadronsSubstrate.EventPassages
import HadronsSubstrate.Values
import HadronsSubstrate.ColemanGlashow

/-! # HadronsSubstrate

The hadron level of the system tower: quark composites (the nucleons and the light mesons), their
mass ledgers (`CompositeMasses`, `MesonMasses`), composite states, occupancy and the nucleon
interface (`NucleonInterface`, a `PersistenceMechanics.Execution.CompositeExecution`). Built on
`ParticleAction` and `ParticleConstants`; hadron decays are in `HadronsTransitions`.
-/
