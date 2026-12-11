import PMConstants.ExchangeAxis
import PMAction.GenerationWalls
import PersistenceMechanics.InformationTransfer

/-!
# Node boundaries: crossing counts for the three transfer classes

This module derives the node-crossing count of each transfer class. The inputs are:

* the class wall `classWall c = side 0 c` (`PMAction.GenerationWalls.side`);
* the reference wall `refWall = false`;
* the in-cycle fact `inCycle_iff`: only class `0` stays in the reference-maintenance cycle.

The resulting legs give back the supplied `TransferMode.adjacent` and `.continuous` flags
(`adjacent_iff_legs`, `continuous_iff_legs`). One reading is not derived: the node's interior is
the reference's wall side. A transfer that needs the reference class supply visits the interior; a
transfer that stays in the cycle ends inside. Deriving that the domain wall is the node's impedance
boundary is the open K3 item.

Downstream, Flavor's path forms use 0, 1 and 2 legs for the in-cycle change (`s12`), the
reference-wall change (`|Vcb|`) and the other-wall change (`|Vub|`).
-/

noncomputable section
namespace PMKAutomaton.NodeBoundary
open PMAction.GenerationWalls PMAction.CarrierEvents PMConstants.ExchangeAxis
open PersistenceMechanics.InformationTransfer

/-- A transfer stays in the cycle when its class has an exchange displacement off the reference
axis `0`. -/
def InCycle (c : Fin 3) : Prop := ∃ d : Carrier c, vector d 0 = 0

/-- **Exactly the reference's class transfers inside the cycle.** -/
theorem inCycle_iff (c : Fin 3) : InCycle c ↔ c = 0 := by
  constructor
  · rintro ⟨d, hd⟩
    by_contra h
    exact PMConstants.ExchangeAxis.spinor_ne c h d hd
  · rintro rfl
    have hpos : 0 < (Finset.univ.filter fun d : Carrier 0 => vector d 0 = 0).card := by
      rw [PMConstants.ExchangeAxis.vector_free]; norm_num
    obtain ⟨d, hd⟩ := Finset.card_pos.mp hpos
    exact ⟨d, (Finset.mem_filter.mp hd).2⟩

/-- The wall of a class in the reference-free label state `0`. -/
def classWall (c : Fin 3) : Bool := side 0 c

/-- The reference's wall (the wall of the reference background). -/
def refWall : Bool := false

/-- **Mode of each transfer (candidate assignment).** -/
def mode (c : Fin 3) : TransferMode :=
  if c = 0 then .inCycle
  else if classWall c = refWall then .referenceWall else .otherWall

/-- **The continuous mode is exactly the in-cycle transfer.** -/
theorem mode_continuous_iff : ∀ c : Fin 3, (mode c).continuous = true ↔ c = 0 := by decide

/-- **Each transfer has its own mode.** -/
theorem modes_distinct : Function.Injective mode := by decide

/-- The assignment: through `0` inCycle, through `2` referenceWall, through `1` otherWall. -/
theorem mode_values :
    mode 0 = .inCycle ∧ mode 2 = .referenceWall ∧ mode 1 = .otherWall := by
  decide

/-- The adjacent pairs of a wall list that differ. -/
def crossings : List Bool → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: t => (if a = b then 0 else 1) + crossings (b :: t)

/-- A class path starts inside when its wall is the reference wall. -/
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

end PMKAutomaton.NodeBoundary
