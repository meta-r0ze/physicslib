import PMHadrons.NucleonBase
import PMAction.Execution.CompositeExecution
import PMAction.Execution.MovingRecord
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


/-- **A quark–antiquark pair: the total colour is unchanged by every shift.** The antiquark's label
moves the opposite way (`-g`), so a meson's total label is readable for any colour group; a lone
quark's is not (`one_part_total_unreadable`). -/
theorem pair_total_readable {G : Type*} [AddCommGroup G] (a b g : G) : (a + g) + (b - g) = a + b := by
  abel

/-- **No colour flux out: the boundary transfer is admissible.** -/
theorem no_flux_admissible (reserve source load : ℝ) (hr : 0 ≤ reserve) :
    PersistenceMechanics.ImpedanceMatching.Admissible 0 reserve source load := by
  unfold PersistenceMechanics.ImpedanceMatching.Admissible
    PersistenceMechanics.ImpedanceMatching.reflected
  simpa using hr

/-! ## The nucleon assembled

Three light records (`MovingRecord.LightParams.record`: light mass `m`, motion `epsilon`), a
binding Protocol `b`, and the interface: overhead the cone's phase `Delta`, capacity `cap`, colour
labels `0, 1, 2` relative to part `0`, no incident flux. `nucleon_persists`: with each part's
eigenphase within `pi`, a coherent binding, `Delta <= cap` and a nonnegative reserve, the nucleon
persists, given its whole (the record of its collective coordinates, `w`) persists. With `nucleon_binding_capacity` (any persisting nucleon has `cap > 10 pi`) this brackets
the binding's capacity. Inputs: the light masses (PMAction TODO, calibration chain), the binding
Protocol, the capacity value. -/

open PMAction.Execution.MovingRecord PersistenceMechanics.UnitaryPillars in
/-- The nucleon as a composite execution. -/
def nucleon {Q : Type*} (q : Fin 3 → LightParams) (τ : ℝ) (hτ : 0 < τ) (b : Q) (cap reserve : ℝ)
    (w : AdmittedExecution ℝ UnitaryProtocol) :
    CompositeExecution ℝ UnitaryProtocol Q 3 (ZMod 3) where
  part i := (q i).record τ hτ
  binding := b
  whole := w
  interface :=
    { overhead := Delta
      overhead_nonneg := by positivity
      capacity := cap
      label := ![0, 1, 2]
      ref := 0
      incident := 0
      reserve := reserve
      source := 1
      load := 1 }

open PMAction.Execution.MovingRecord PersistenceMechanics.UnitaryPillars in
/-- **The nucleon persists** given its parts, a coherent binding and enough capacity. -/
theorem nucleon_persists {Q : Type*} [ProtocolReading Q] (q : Fin 3 → LightParams) (τ : ℝ)
    (hτ : 0 < τ) (b : Q) (cap reserve : ℝ) (w : AdmittedExecution ℝ UnitaryProtocol)
    (hw : w.Persists) (hb : ProtocolReading.Coherent b)
    (hq : ∀ i, lightEnergy (q i).ε (q i).m * τ ≤ Real.pi) (hcap : (Delta : ℝ) ≤ cap)
    (hr : 0 ≤ reserve) : (nucleon q τ hτ b cap reserve w).Persists := by
  have hpart : ∀ i, ((nucleon q τ hτ b cap reserve w).part i).Persists := fun i =>
    PMAction.Execution.RestExecution.restExecution_persists _
      (movingProtocol_coherent (q i).ε (q i).m _ (q i).hε _ _ (q i).hm) _ _ (hq i)
  have hslack : 0 ≤ (nucleon q τ hτ b cap reserve w).slack := by
    unfold CompositeExecution.slack
    refine Finset.sum_nonneg fun i _ => ?_
    have := hq i
    show 0 ≤ Real.pi - lightEnergy (q i).ε (q i).m * τ
    linarith
  refine ⟨hpart, hb, ?_, no_flux_admissible reserve 1 1 hr, hw⟩
  show (Delta : ℝ) ≤ cap + _
  linarith

end PMHadrons.NucleonInterface
