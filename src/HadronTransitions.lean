import HadronTransitions.BetaCalibration
import HadronTransitions.BoundStateOverlap
import HadronTransitions.ChannelClass
import HadronTransitions.ChannelMap
import HadronTransitions.ChargedCurrentRate
import HadronTransitions.CompositePhaseSpace
import HadronTransitions.CubeScales
import HadronTransitions.Emission
import HadronTransitions.EmissionScale
import HadronTransitions.EmissionSpace
import HadronTransitions.HadronicMatrixElement
import HadronTransitions.KaonPionRatio
import HadronTransitions.KaonSemileptonic
import HadronTransitions.KaonTransition
import HadronTransitions.KaonWidth
import HadronTransitions.MesonFiniteChannels
import HadronTransitions.NeutralPionWidth
import HadronTransitions.NeutronContinuum
import HadronTransitions.NeutronPrediction
import HadronTransitions.NeutronRate
import HadronTransitions.NeutronLight
import HadronTransitions.NeutronPillars
import HadronTransitions.NeutronTransition
import HadronTransitions.OpenChannel
import HadronTransitions.Particle
import HadronTransitions.ParticleChannels
import HadronTransitions.PionCloud
import HadronTransitions.OnePlace
import HadronTransitions.PairToLight
import HadronTransitions.PionTransition
import HadronTransitions.PionWidth
import HadronTransitions.ShortDistanceRunning
import HadronTransitions.TauHadronic
import HadronTransitions.Values

/-! # HadronTransitions

One hadron becomes its products: the species decay ledger (`Particle`), the first open channel's
class (`ChannelClass`), the neutron, pion and kaon widths and lifetimes, their channels, emission
and matrix elements. Reads the masses of `HadronConstants`; sits below `HadronTransfer`. -/
