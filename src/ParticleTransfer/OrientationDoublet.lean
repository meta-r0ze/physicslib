import ParticleAction.Transfer.ExchangeConventions
import ParticleAction.Transfer.InCycleEvent
import ParticleAction.RefreshMap
import Mathlib.Tactic

/-!
# Coordinate orientation and the retained bank

The finite two-wall pair has orientation f = t+1 and omitted class -t-f.
The first lemmas describe the legacy candidate that identified this
orientation with the weak partner. In the current ParticleAction encoding the ordered
live/companion classes instead retain the bank, while the weak sign is a
separate label. The later classOrder lemmas check that encoding directly.
No orientation candidate here is a native charged-current firing law.

The canonical reference omitted-class exchange reverses the coordinate
orientation and exchanges the two node edges. It fixes the reference key and
exchanges clock with neither key under the certified ParticleAction transport. It is
not ParticleAction's raw clock exchange, and naming it mu/tau needs a physical basis map.
-/

namespace ParticleTransfer.OrientationDoublet

/-- Orientation of a two-wall pair: positive when the wall-`F` class follows the wall-`T` class. -/
def orient (t f : Fin 3) : Bool := decide (f = t + 1)

/-- **Shifting the wall-`F` class to the third class reverses the orientation.** -/
theorem wall_F_shift_flips : ∀ t f f' : Fin 3, t ≠ f → f' ≠ t → f' ≠ f →
    orient t f' = !orient t f := by decide

/-- **Shifting the wall-`T` class to the third class reverses the orientation.** -/
theorem wall_T_shift_flips : ∀ t t' f : Fin 3, t ≠ f → t' ≠ f → t' ≠ t →
    orient t' f = !orient t f := by decide

/-- **The root move by the label exchanges the walls' classes and reverses the orientation.** -/
theorem root_move_flips : ∀ t f : Fin 3, t ≠ f → orient f t = !orient t f := by decide

/-- The generation of a pair is the class it omits. -/
def gen (t f : Fin 3) : Fin 3 := -t - f

/-- **No single move changes the generation and keeps the orientation.** -/
theorem no_neutral_change : ∀ t f t' f' : Fin 3, t ≠ f → t' ≠ f' →
    ((t = t' ∧ f ≠ f') ∨ (f = f' ∧ t ≠ t') ∨ (t' = f ∧ f' = t)) →
    gen t f ≠ gen t' f' → orient t' f' ≠ orient t f := by
  intro t f t' f'
  fin_cases t <;> fin_cases f <;> fin_cases t' <;> fin_cases f' <;> simp [gen, orient]

/-- **The `s ↔ c` exchange reverses the orientation** of every two-wall pair, and relabels the
generation by the same exchange. -/
theorem reference_exchange_reverses : ∀ t f : Fin 3, t ≠ f →
    orient (ParticleAction.Transfer.ExchangeConventions.referenceOmittedExchange t) (ParticleAction.Transfer.ExchangeConventions.referenceOmittedExchange f) = !orient t f ∧ gen (ParticleAction.Transfer.ExchangeConventions.referenceOmittedExchange t) (ParticleAction.Transfer.ExchangeConventions.referenceOmittedExchange f) = ParticleAction.Transfer.ExchangeConventions.referenceOmittedExchange (gen t f) := by
  decide

/-- **It maps one node edge onto the other with up and down exchanged**: the up state of generation
`1` holding the reference's class on wall `F`, `(2, 0)`, goes to the down state of generation `2`
holding it, `(1, 0)`; the edge `1 → 0` becomes the reverse of the edge `0 → 2`. -/
theorem reference_exchange_node_edges :
    (orient 2 0 = true ∧ gen 2 0 = 1) ∧ (orient (ParticleAction.Transfer.ExchangeConventions.referenceOmittedExchange 2) (ParticleAction.Transfer.ExchangeConventions.referenceOmittedExchange 0) = false ∧ gen (ParticleAction.Transfer.ExchangeConventions.referenceOmittedExchange 2) (ParticleAction.Transfer.ExchangeConventions.referenceOmittedExchange 0) = 2) ∧
    (orient 2 1 = false ∧ gen 2 1 = 0) ∧ (orient (ParticleAction.Transfer.ExchangeConventions.referenceOmittedExchange 2) (ParticleAction.Transfer.ExchangeConventions.referenceOmittedExchange 1) = true ∧ gen (ParticleAction.Transfer.ExchangeConventions.referenceOmittedExchange 2) (ParticleAction.Transfer.ExchangeConventions.referenceOmittedExchange 1) = 0) := by
  decide

open E8Action.GluedRegister ParticleAction.ControlledGluedRegister
open ParticleAction.ProtocolInventory E8Constants.PacketGaugeActions

/-- Read the two classes in live/companion order, as in the tagged in-cycle event. -/
def classOrder (g : Fin 3) (c : Channels) : Fin 3 × Fin 3 :=
  (wallClass g (active c), wallClass g (!active c))

/-- In this register the class orientation records the bank. -/
theorem classOrder_orientation (g : Fin 3) (c : Channels) :
    orient (classOrder g c).1 (classOrder g c).2 = !active c := by
  have h : ∀ (g : Fin 3) (b : Bool), orient (wallClass g b) (wallClass g (!b)) = !b := by
    decide +kernel
  exact h g (active c)

/-- At fixed generation the weak refresh preserves both ordered classes. -/
theorem weak_classOrder (g : Fin 3) (c : Channels) :
    classOrder g (flipWeak c) = classOrder g c := by
  simp [classOrder, weak_active]

/-- At fixed generation a class-order reversal changes banks. -/
theorem swapped_classOrder_iff (g : Fin 3) (c d : Channels) :
    classOrder g d = (classOrder g c).swap ↔ active d = !active c := by
  constructor
  · intro h
    exact wallClass_injective g (congrArg Prod.fst h)
  · intro h
    simp [classOrder, h]

/-- The weak refresh cannot realize the class-order reversal on this register. -/
theorem weak_classOrder_ne_swap (g : Fin 3) (c : Channels) :
    classOrder g (flipWeak c) ≠ (classOrder g c).swap := by
  rw [ne_eq, swapped_classOrder_iff, weak_active]
  cases active c <;> decide

/-- The selected active in-cycle word changes the weak partner and generation
while preserving the live/companion orientation. -/
theorem selected_inCycle_preserves_orientation (c : Channels) (amp : Fin 8)
    (hc : active c = true) :
    ParticleAction.Transfer.InCycleEvent.runSelected true (encode 2 c amp) = encode 1 (flipWeak c) amp ∧
    flipWeak c ≠ c ∧
    orient (classOrder 1 (flipWeak c)).1 (classOrder 1 (flipWeak c)).2 =
      orient (classOrder 2 c).1 (classOrder 2 c).2 := by
  refine ⟨?_, (ParticleAction.RefreshMap.moves_iff_active c).mpr hc, ?_⟩
  · simpa [hc] using ParticleAction.Transfer.InCycleEvent.selected_encode 2 c amp
  · simp only [classOrder_orientation, weak_active]

end ParticleTransfer.OrientationDoublet
