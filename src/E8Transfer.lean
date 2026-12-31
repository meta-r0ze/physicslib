import E8Transfer.NodeElimination
import E8Transfer.ReferenceRouting
import E8Transfer.ReferenceNode
import E8Transfer.ReferenceNodeBoundary
import E8Transfer.CarrierAdmittance
import E8Transfer.ReferenceClassHop
import E8Transfer.SelectiveCarrierRouting
import E8Transfer.WallTransfer
import E8Transfer.WallHopPhase
import E8Transfer.CertainTransferRate
import E8Transfer.HeavyLink

/-! E8Transfer: how information crosses between nodes of the E8 substrate. The three
transfer modes are `PersistenceMechanics.InformationTransfer`; this library is their E8
instance: node elimination, routes through or around the reference,
transfer across a wall and its phase, and transfer rates. -/
