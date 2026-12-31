import HadronAction.LightContent
import HadronAction.ElectricReader
import HadronAction.ClosedHold
import HadronAction.EventPassages
import HadronAction.HadronForm
import HadronAction.JointRoutine
import HadronAction.ElectricSplit
import HadronAction.FieldPillars
import HadronAction.PriceOut
import HadronAction.VacuumRoom
import HadronAction.RestTotal
import HadronAction.OddQuark
import HadronAction.ClockReserve
import HadronAction.HeldNucleon
import HadronAction.InterfaceBilling
import HadronAction.NucleonOperations
import HadronAction.NucleonAllocation
import HadronAction.NucleonGross
import HadronAction.PionExecution
import HadronAction.PionLink
import HadronAction.PionMaintenance
import HadronAction.MesonInventory
import HadronAction.KaonExecution
import HadronAction.NucleonContent
import HadronAction.NucleonSpin
import HadronAction.BaryonTick
import HadronAction.PairExchange
import HadronAction.ExchangePhase
import HadronAction.SpinRate
import HadronAction.ColourSpin
import HadronAction.CommonRate
import HadronAction.Orbit
import HadronAction.ProtonNeutron
import HadronAction.Together
import HadronAction.ReturnRate
import HadronAction.SpinRoom
import HadronAction.TotalPillars
import HadronAction.AxialRoom
import HadronAction.AnyBaryon
import HadronAction.PairPillars
import HadronAction.TurnedVacuum
import HadronAction.WideJoin
import HadronAction.EvenSplit
import HadronAction.FilledWaves
import HadronAction.TurnSpeed

/-! # HadronAction

The composite's own execution: the closure, charge, line parts and cover returns read from the parts
(`HadronForm`), the closed hold's tier-indexed regulation (`ClosedHold`), the nucleon as a
`PersistenceMechanics.Execution.CompositeExecution` (`NucleonInterface`), its refresh (`NucleonInventory`) and the records an event
on a coloured constituent moves (`EventPassages`). -/
