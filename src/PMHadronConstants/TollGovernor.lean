import PMSubstrate.PersistenceEvents
import PMSubstrate.PhysicalBridge
import PMSubstrate.ImpedanceTerms
import PMSubstrate.PersistenceCounts
import Mathlib.Tactic

/-!

# Boundary weights and uniform cycle shares used by composite proposals

This module reuses the substrate Toll event's finite cardinality/weight and a uniform
cycle-credit identity. Neither constructs a composite's six-pillar execution.

`emissionBoundary_weight` identifies a specified finite event fraction with `tollTerm`.
Reading that fraction as a physical emission boundary is an application input, not a
positive duration floor for `PillarNecessity.Toll`. Likewise `governorPerSlot` follows from
an explicitly supplied translation-invariant total credit. It is not a feedback recurrence
or a proof of `PillarNecessity.Governor`. `governor_restricts` is finite-set monotonicity.
The physical event admission, clock, update, drift, demand and feedback observable remain
open; the names of the constants do not assign a pillar to an unconstructed whole.
-/

namespace PMHadronConstants.TollGovernor

open Finset
open PMSubstrate.E8Values

/-! ## Toll: the composite's emission boundary -/

/-- The composite's emission boundary: `χ = 2` orientations of the exposed leg times
`R_M − σ = 167` target addresses that avoid its own `σ` embedded addresses. It is the Toll event. -/
abbrev EmissionBoundary := PMSubstrate.TollBoundaryWitness

theorem emissionBoundary_card : Fintype.card EmissionBoundary = 334 := by
  simp [EmissionBoundary, PMSubstrate.TollBoundaryWitness]

/-- The composite's emission boundary weight: the Toll term. -/
noncomputable def emissionWeight : ℝ := PMSubstrate.tollTerm PMSubstrate.baseline

theorem emissionWeight_eq_toll : emissionWeight = PMSubstrate.tollTerm PMSubstrate.baseline :=
  rfl

theorem emissionWeight_pos : 0 < emissionWeight := by
  rw [emissionWeight_eq_toll]
  unfold PMSubstrate.tollTerm PMSubstrate.baseline
  norm_num [PMSubstrate.Parameters.nodeCapacity, PMSubstrate.Parameters.resolution,
    PMSubstrate.Parameters.embeddingDimension, PMSubstrate.Parameters.eulerCharacteristic]

/-- **The emission boundary weight is the Toll term** (`PMSubstrate.uniform_toll`). -/
theorem emissionBoundary_weight :
    (PMSubstrate.tollBoundaryEvent.card : ℝ) / Fintype.card PMSubstrate.TollSampleSpace =
      PMSubstrate.tollTerm PMSubstrate.baseline :=
  PMSubstrate.uniform_toll

/-- A carrier cannot be emitted into the composite's own `σ` embedded addresses: the
non-aliasing target fraction is `(R_M − σ)/R_M = 167/172` (`PMSubstrate.TollFilters.nonaliasing_prob`). -/
theorem emission_nonaliasing :
    (((RM : ℝ) - (sigma : ℝ)) / (RM : ℝ)) = 167 / 172 := by
  rw [PMSubstrate.E8Values.RM_eq, PMSubstrate.E8Values.sigma_eq]
  norm_num

/-- The self-aliasing fraction a boundary transition must avoid, `σ/R_M = 5/172`. -/
theorem emission_self_aliasing : ((sigma : ℝ) / (RM : ℝ)) = 5 / 172 := by
  rw [PMSubstrate.E8Values.sigma_eq, PMSubstrate.E8Values.RM_eq]
  norm_num

/-! ## Uniform cycle credit (no feedback model) -/

/-- **The proposed per-slot credit under explicit symmetry and total.** A `χ`-credit over the `Δ`-cycle invariant
under the clock advance is uniform, `χ/Δ = 2/43` per slot
(`PMSubstrate.ImpedanceTerms.governor_uniform`). -/
theorem governorPerSlot (f : ZMod 43 → ℝ) (h : ∀ i, f (i + 1) = f i)
    (htot : ∑ i, f i = 2) : ∀ i, f i = 2 / 43 :=
  PMSubstrate.ImpedanceTerms.governor_baseline f h htot

/-- **The specified uniform credits sum to `χ` over `Δ` slots.** -/
theorem governorCycleTotal : (43 : ℝ) * (2 / 43) = 2 := by norm_num

/-- Governor restricts: it never increases the transition count
(`PMSubstrate.PersistenceCounts.restriction_lowers`). -/
theorem governor_restricts {T : Type*} (B : Finset T) (keep : T → Prop) [DecidablePred keep] :
    (B.filter keep).card ≤ B.card :=
  PMSubstrate.PersistenceCounts.restriction_lowers B keep

/-! ## Both pillars are already in the cell cost

The composite's per-cell cost is the sum of all six pillars (`PMHadrons.MesonMasses.geometricIndex_pillars`),
an algebraic decomposition. It supplies neither the composite's transition duration floor nor
its feedback law; those require a specified admitted execution. -/

end PMHadronConstants.TollGovernor
