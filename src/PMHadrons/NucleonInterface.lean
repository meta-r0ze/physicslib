import PMHadrons.NucleonBase
import PMAction.Execution.CompositeExecution
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The nucleon as a composite: its binding holds its own lines

The nucleon holds the `Delta^2` events of the causal cone (`NucleonBase.causalCone_eq_sq`). In phase
per tick that is `Delta` (`nucleon_phase`: `massEvents Delta = Delta^2`, the electron's one event
being `1/Delta` per tick). Read the nucleon as a `PMAction.Execution.CompositeExecution` of three
parts whose interface overhead is that phase.

`nucleon_binding_capacity`: with one line per part (intake at most `pi` per tick), a persisting
nucleon's interface has capacity above `10 pi`: the binding holds more than ten lines of its own,
fourteen lines in all (`43 > 13 pi`). So the nucleon's mass is not its parts': it is the cells its
binding occupies, as `PMHadrons.Occupancy` and `NucleonBase` state (the occupancy, not the
constituent list, sets the mass).

Labels and boundary (below): a baryon's total colour triality is readable, a lone quark's is not
(`three_parts_total_readable`, `one_part_total_unreadable`); no colour flux crosses a singlet's
boundary (`no_flux_admissible`).

Readings: the nucleon's overhead per tick is its cone (`hov`); each part has one line; colour
labels in the triality group `ZMod 3`. Paper III's three rules are the frame being tested here, not
an authority: the capacity term came from this instance, not from the paper.
-/

noncomputable section
namespace PMHadrons.NucleonInterface
open PMSubstrate.E8Values PMSubstrate.OccupancyCost PMAction.Execution
open PersistenceMechanics.PillarNecessity

/-- The cone's `Delta^2` events are a phase of `Delta` per tick. -/
theorem nucleon_phase : massEvents (Delta : ℝ) = (NucleonBase.causalCone : ℝ) := by
  rw [massEvents_eq, NucleonBase.causalCone_eq_sq]
  push_cast
  ring

/-- **The nucleon's binding holds more than ten lines of its own.** -/
theorem nucleon_binding_capacity {E : Type*} [NormedAddCommGroup E] {P Q G : Type*}
    [ProtocolReading P] [ProtocolReading Q] (c : CompositeExecution E P Q 3 G) (hp : c.Persists)
    (hov : c.interface.overhead = Delta)
    (hin : ∀ i, (c.part i).model.intake ≤ Real.pi) (hd : ∀ i, 0 ≤ (c.part i).model.demand) :
    10 * Real.pi < c.interface.capacity := by
  have h := c.own_capacity_needed hp hin hd
  rw [hov, Delta_eq] at h
  push_cast at h
  linarith [Real.pi_lt_d2]

/-! ## Labels and boundary

The composite reads its parts' labels up to one global shift (`CompositeExecution.reads_up_to_shift`).
Take colour labels in the triality group `ZMod 3` (D4's three carrier classes). The total label of
`n` parts moves by `n g` under a shift `g` (`total_shift`), so it is readable exactly when `n g = 0`
for every `g`: for three parts, every shift (`three_parts_total_readable`); for one part, no nonzero
shift (`one_part_total_unreadable`). A baryon's total colour is readable; a lone quark's is not.

Boundary: a colour singlet sends no mean colour flux across its boundary (PMAction `ColourSinglet`),
so the incident load is zero and the transfer is admissible for any nonnegative reserve
(`no_flux_admissible`). -/

/-- The total label moves by `n g` under a global shift `g`. -/
theorem total_shift {n : ℕ} (label : Fin n → ZMod 3) (g : ZMod 3) :
    ∑ i, (label i + g) = ∑ i, label i + n • g := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]

/-- **Three parts: the total colour is unchanged by every shift.** -/
theorem three_parts_total_readable (label : Fin 3 → ZMod 3) (g : ZMod 3) :
    ∑ i, (label i + g) = ∑ i, label i := by
  rw [total_shift]
  have : (3 : ℕ) • g = 0 := by
    rw [nsmul_eq_mul]
    have h3 : ((3 : ℕ) : ZMod 3) = 0 := by decide
    rw [h3, zero_mul]
  rw [this, add_zero]

/-- **One part: a nonzero shift changes the total**, so a lone label is not readable. -/
theorem one_part_total_unreadable (label : Fin 1 → ZMod 3) (g : ZMod 3) (hg : g ≠ 0) :
    ∑ i, (label i + g) ≠ ∑ i, label i := by
  rw [total_shift]
  intro h
  apply hg
  simpa using h

/-- **No colour flux out: the boundary transfer is admissible.** -/
theorem no_flux_admissible (reserve source load : ℝ) (hr : 0 ≤ reserve) :
    PersistenceMechanics.ImpedanceMatching.Admissible 0 reserve source load := by
  unfold PersistenceMechanics.ImpedanceMatching.Admissible
    PersistenceMechanics.ImpedanceMatching.reflected
  simpa using hr

end PMHadrons.NucleonInterface
