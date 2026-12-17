import ParticleAction.NodeBoundary
import ParticleAction.Transfer.ExchangeConventions
import ParticleAction.Transfer.ExchangeChirality

/-!
**Status (2026-11).** `ParticleAction.NodeBoundary.inCycle_iff` is a carrier fact. Reading "the other two transfers change the
channel type and cross the reference node" from it uses the lepton-axis rule on wire carriers, which the
2026-11 correction withdraws (`ExchangeAxis` status). The same routing (only the transfer through the
reference's class is direct) is derived from the reference's stationarity in `ReferenceRouting`.

# The label state transfers on E8 and their types

Each pair of label states transfers through the one glue class both contain
(`E8Action.GenerationLabel.transition_class`, `ParticleAction.Transfer.ExchangeChirality.hop_class`). Generation `g` omits
class `g` and carries `g + 1` and `g − 1` (`E8Action.GenerationWalls.side`), so the transfer through
class `c` joins label states `c + 1` and `c − 1` (`ends`). The reference's class is the vector class
`0` (`E8Constants.CarrierRepresentation`), and label state `0`, which omits it, is the
reference-free label state.

**What is derived.**
* `ParticleAction.NodeBoundary.inCycle_iff`: a class has an exchange displacement off the reference axis exactly when it is the
  reference's class (`E8Constants.ExchangeAxis.vector_free`, `spinor_ne`). So exactly one transfer (through `0`,
  label states `1` and `2`) stays inside the maintenance cycle; the other two change the channel type
  and need the reference node's class supply. The class vertex has degree two
  (`LinkKronComparison.two_leg_from_incidence`); identifying these legs with timed node entry
  and exit still needs the adjacency execution below.
* `node_walls_opposite`, `reference_omitted_exchange_flips_wall`: the two node-crossing classes sit on opposite walls of the
  reference-free label state (`ParticleAction.Transfer.ExchangeChirality.free_generation_split`), and the class swap fixing
  the reference exchanges them while flipping the wall.
* `three_types`: the data a one-wall current can see, (in-cycle?, wall), separate all three
  transfers. `two_types_blind`: without the wall (a probe symmetric under wall exchange, for which
  swap × exchange is a symmetry, `ParticleAction.Transfer.ExchangeChirality.swap_with_exchange`) the two node crossings are
  one type. The charged current couples to one wall (`E8Action.WallChiralCurrent`), so the substrate
  has exactly three transfer types as the charged current sees them, and two otherwise.

**Change assignment (candidate).** `mode`: the in-cycle transfer is the in-cycle change; a node
crossing whose class sits on the reference's wall is the reference-wall change; the one on the other wall
is the other-wall change. Derived part: `ParticleAction.NodeBoundary.mode_continuous_iff` with `ParticleAction.NodeBoundary.inCycle_iff`, the continuous mode is
exactly the transfer that stays in the cycle. The crossing count is derived in
`ParticleAction.NodeBoundary.legs`, from the reading that the node's interior is the reference's
wall side. The reference wall is `false`, the wall of the reference background in
`E8Action.ReferenceDetuning` and `E8Action.ReferenceWallFactorization`.

The adjacency test does not close at the primitive level. `CarrierActions.weak`
acts on two vector-carrier banks: sign reversal on the reference bank and identity
on the other. `EventTransfer.refresh_moves_reference` and `refresh_fixes_other`
check that action. They specify no spinor-class maintenance primitive or slot.
`ParticleAction.Transfer.RefreshLabel.refresh_not_label_change` separates that sign reversal from a
single-wall label shift: refresh preserves the generation label. The stationary
reference wall therefore fixes neither a hop's first primitive nor its slot.
`SubstrateSchedule.Service` labels channel opportunities, and its reference
booking is free. An admitted joint execution must identify the class-2 first
primitive with reference maintenance on the same carrier, wall and slot, and
realize the class-1 path as one node entry followed by one exit. This missing
fact is tracked in SCOPE, "Reference promotion service" (ParticleTransfer TODO), rather than assumed by a new theorem.

**Which label states each joins.** `mode_ends`: the in-cycle change joins label states `1` and `2`, the
promotion `0` and `1`, the other-wall change `0` and `2`; label state `0` is the label-`v` label state, the one whose
two transfers both cross the node (`E8Action.LabelInsertion.label_v_mixings_cross`). The readout as
matrix elements (e8p prints the in-cycle change as `s₁₂`, the reference-wall change as `|V_cb|`, the other-wall change as `|V_ub|`)
names label state `1` the second and `2` the first, the wall-naming convention
(`GenerationWalls.balanced_classification`; a wall-naming convention, not a
physical mass-order theorem); which protocols read which transfers is
ParticleAction.
-/

namespace ParticleTransfer.TransferGraph
open ParticleAction.NodeBoundary E8Action.GenerationWalls

/-- The transfer through class `c` joins label states `c + 1` and `c − 1`. -/
def ends (c : Fin 3) : Fin 3 × Fin 3 := (c + 1, c - 1)

/-- **Both ends contain the class, and the ends differ.** Generation `g` omits class `g`. -/
theorem ends_share : ∀ c : Fin 3, (ends c).1 ≠ (ends c).2 ∧ c ≠ (ends c).1 ∧ c ≠ (ends c).2 := by
  decide

/-- **Every pair of label states has its transfer.** -/
theorem every_pair : ∀ g g' : Fin 3, g ≠ g' → ∃ c : Fin 3, ends c = (g, g') ∨ ends c = (g', g) := by
  decide

/-- **The two node-crossing classes sit on opposite walls.** -/
theorem node_walls_opposite : classWall 1 ≠ classWall 2 := by decide

/-- **The class swap fixing the reference exchanges the node crossings and flips the wall.** -/
theorem reference_omitted_exchange_flips_wall : ParticleAction.Transfer.ExchangeConventions.referenceOmittedExchange 0 = 0 ∧ ParticleAction.Transfer.ExchangeConventions.referenceOmittedExchange 1 = 2 ∧
    ∀ c : Fin 3, c ≠ 0 → classWall (ParticleAction.Transfer.ExchangeConventions.referenceOmittedExchange c) = !classWall c := by
  decide

/-- What a current coupled to one wall sees of a transfer: in-cycle or not, and its wall. -/
def typeData (c : Fin 3) : Bool × Bool := (decide (c = 0), classWall c)

/-- **Three transfer types** as a one-wall current sees them. -/
theorem three_types : Function.Injective typeData := by decide

/-- What a probe symmetric under wall exchange sees: in-cycle or not. -/
def typeBlind (c : Fin 3) : Bool := decide (c = 0)

/-- **Two transfer types** for a wall-symmetric probe. -/
theorem two_types_blind : typeBlind 1 = typeBlind 2 ∧ typeBlind 0 ≠ typeBlind 1 := by decide

/-- The reference-wall change joins label states `0` and `1`, the other-wall change `0` and `2`, the in-cycle change `1` and `2`. -/
theorem mode_ends : ends 2 = (0, 1) ∧ ends 1 = (2, 0) ∧ ends 0 = (1, 2) := by decide

end ParticleTransfer.TransferGraph
