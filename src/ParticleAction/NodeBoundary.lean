import E8Constants.ExchangeAxis
import E8Action.GenerationWalls
import E8Action.ChiralityConvention
import ParticleSubstrate.GenerationIndex
import ParticleSubstrate.NodeCarriers
import PersistenceMechanics.InformationTransfer

/-!
# Node boundaries: crossing counts for the three transfer classes

This module derives the node-crossing count of each transfer class. The definitions and inputs are:

* the class wall `classWall c = side 0 c` (`E8Action.GenerationWalls.side`);
* the reference wall `refWall = false`, derived from the reference's support
  (`reference_support_wall`);
* the in-cycle fact `inCycle_iff`: only class `0` stays in the reference-maintenance cycle.

The resulting legs give back the supplied `TransferMode.adjacent` and `.continuous` flags
(`adjacent_iff_legs`, `continuous_iff_legs`).

**The node's interior is what its record couples to.** The reference's support lies only on the
second wall (`reference_support_wall`, `reference_support_nonempty`). The reference couples to its
own wall and to no block on the other wall (`couples_iff`). A class starts inside exactly when the
reference couples to its wall (`startsInside_iff_couples`). This uses the cited PM reading of the
composite's interface, the cells it occupies
(`PersistenceMechanics.Execution.CompositeExecution.Interface`): a system's interior is what its
held record couples to.

The two balanced wall incidences (`GenerationIndex.incidence`) rename both walls together, so the
leg counts do not change.

Downstream, Flavor's path forms use 0, 1 and 2 legs for the in-cycle change (`s12`), the
reference-wall change (`|Vcb|`) and the other-wall change (`|Vub|`).
-/

noncomputable section
namespace ParticleAction.NodeBoundary
open E8Action E8Action.GenerationWalls E8Action.CarrierEvents E8Constants.ExchangeAxis
open ParticleSubstrate.GenerationIndex ParticleSubstrate.NodeCarriers
open E8Action.ConcreteFermion Matrix
open PersistenceMechanics.InformationTransfer

/-- A transfer stays in the cycle when its class has an exchange displacement off the reference
axis `0`. -/
def InCycle (c : Fin 3) : Prop := ∃ d : Carrier c, vector d 0 = 0

/-- **Exactly the reference's class transfers inside the cycle.** -/
theorem inCycle_iff (c : Fin 3) : InCycle c ↔ c = 0 := by
  constructor
  · rintro ⟨d, hd⟩
    by_contra h
    exact E8Constants.ExchangeAxis.spinor_ne c h d hd
  · rintro rfl
    have hpos : 0 < (Finset.univ.filter fun d : Carrier 0 => vector d 0 = 0).card := by
      rw [E8Constants.ExchangeAxis.vector_free]; norm_num
    obtain ⟨d, hd⟩ := Finset.card_pos.mp hpos
    exact ⟨d, (Finset.mem_filter.mp hd).2⟩

/-- The wall of a class in the reference-free label state `0`. -/
def classWall (c : Fin 3) : Bool := side 0 c

/-- The reference's wall. The reference's support lies on this wall
(`reference_support_wall`). -/
def refWall : Bool := false

/-- **Mode of each transfer.** Agrees with the leg counts (`adjacent_iff_legs`,
`continuous_iff_legs`). -/
def mode (c : Fin 3) : TransferMode :=
  if c = 0 then .conduction
  else if classWall c = refWall then .promotion else .jump

/-- **The continuous mode is exactly the in-cycle transfer.** -/
theorem mode_continuous_iff : ∀ c : Fin 3, (mode c).continuous = true ↔ c = 0 := by decide

/-- **Each transfer has its own mode.** -/
theorem modes_distinct : Function.Injective mode := by decide

/-- The assignment: through `0` inCycle, through `2` referenceWall, through `1` otherWall. -/
theorem mode_values :
    mode 0 = .conduction ∧ mode 2 = .promotion ∧ mode 1 = .jump := by
  decide

/-- The adjacent pairs of a wall list that differ. -/
def crossings : List Bool → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: t => (if a = b then 0 else 1) + crossings (b :: t)

/-- A class path starts inside when its wall is the wall the reference couples to
(`startsInside_iff_couples`). -/
def startsInside (c : Fin 3) : Bool := classWall c == refWall

/-- A transfer needs the reference class supply unless it is in the cycle. -/
def needsSupply (c : Fin 3) : Bool := decide (c ≠ 0)

/-- A transfer ends inside exactly when it stays in the cycle. -/
def endsInside (c : Fin 3) : Bool := decide (c = 0)

theorem needsSupply_iff (c : Fin 3) : needsSupply c = true ↔ ¬ InCycle c := by
  rw [inCycle_iff]
  by_cases h : c = 0 <;> simp [needsSupply, h]

theorem endsInside_iff (c : Fin 3) : endsInside c = true ↔ InCycle c := by
  rw [inCycle_iff]
  by_cases h : c = 0 <;> simp [endsInside, h]

/-- The wall path of a class: start, an interior visit if needed, end. -/
def path (c : Fin 3) : List Bool :=
  [startsInside c] ++ (if needsSupply c then [true] else []) ++ [endsInside c]

/-- Number of node crossings of a class path. -/
def legs (c : Fin 3) : ℕ := crossings (path c)

theorem legs_values : legs 0 = 0 ∧ legs 2 = 1 ∧ legs 1 = 2 := by decide

theorem adjacent_iff_legs : ∀ c : Fin 3, (mode c).adjacent = decide (legs c ≤ 1) := by decide

theorem continuous_iff_legs : ∀ c : Fin 3, (mode c).continuous = decide (legs c = 0) := by decide

theorem class_two_starts_inside : startsInside 2 = true ∧ startsInside 1 = false := by decide

/-! ## The node's interior is what its record couples to -/

/-- A block on one wall of the two-wall site space. The first block is wall `true`, the second is
wall `false`, matching `ParticleSubstrate.ParticleSubstrate.GenerationIndex.wall`. -/
def wallBlock (w : Bool) (B : Spin) : Matrix Sites Sites ℂ :=
  if w then fromBlocks B 0 0 0 else fromBlocks 0 0 0 B

/-- The reference couples to a wall when some block on that wall acts on it. -/
def Couples (r : Fin 2 → ℂ) (w : Bool) : Prop :=
  ∃ B : Spin, wallBlock w B *ᵥ ChiralityConvention.physicalBackground r ≠ 0

/-- **The reference's support lies on the reference wall.** -/
theorem reference_support_wall (r : Fin 2 → ℂ) (x : Sites)
    (hx : ChiralityConvention.physicalBackground r x ≠ 0) : ParticleSubstrate.GenerationIndex.wall x = refWall := by
  rcases x with i | i <;>
    simp [ChiralityConvention.physicalBackground_apply, ParticleSubstrate.GenerationIndex.wall, refWall] at hx ⊢

/-- **A nonzero reference has nonempty support.** -/
theorem reference_support_nonempty (r : Fin 2 → ℂ) (hr : r ≠ 0) :
    ∃ x, ChiralityConvention.physicalBackground r x ≠ 0 := by
  by_contra h
  apply ChiralityConvention.physicalBackground_ne_zero r hr
  funext x
  by_contra hx
  exact h ⟨x, hx⟩

/-- **No block on the other wall acts on the reference.** -/
theorem other_wall_decoupled (r : Fin 2 → ℂ) : ¬ Couples r (!refWall) := by
  rintro ⟨B, hB⟩
  exact hB (by simpa [wallBlock, refWall] using ParticleSubstrate.NodeCarriers.other_wall_invisible B r)

/-- **The reference couples to its own wall.** -/
theorem refWall_couples (r : Fin 2 → ℂ) (hr : r ≠ 0) : Couples r refWall := by
  refine ⟨1, ?_⟩
  have h : wallBlock refWall (1 : Spin) *ᵥ ChiralityConvention.physicalBackground r =
      ChiralityConvention.physicalBackground r := by
    ext x
    rcases x with i | i
    · simp [wallBlock, refWall, ChiralityConvention.physicalBackground_apply,
        Matrix.fromBlocks, Matrix.mulVec, dotProduct]
    · fin_cases i <;>
        simp [wallBlock, refWall, ChiralityConvention.physicalBackground_apply,
          Matrix.fromBlocks, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  rw [h]
  exact ChiralityConvention.physicalBackground_ne_zero r hr

/-- **For a nonzero reference, exactly its own wall is coupled.** -/
theorem couples_iff (r : Fin 2 → ℂ) (hr : r ≠ 0) (w : Bool) :
    Couples r w ↔ w = refWall := by
  constructor
  · intro hc
    cases w
    · rfl
    · exfalso
      exact other_wall_decoupled r (by simpa [refWall] using hc)
  · intro hw
    rw [hw]
    exact refWall_couples r hr

/-- **A class starts inside exactly when the reference couples to its wall.** -/
theorem startsInside_iff_couples (r : Fin 2 → ℂ) (hr : r ≠ 0) (c : Fin 3) :
    startsInside c = true ↔ Couples r (classWall c) := by
  rw [startsInside, beq_iff_eq, couples_iff r hr]

end ParticleAction.NodeBoundary
