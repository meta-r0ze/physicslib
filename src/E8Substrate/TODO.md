# E8Substrate — open work

The six terms are derived (OVERVIEW, "Six terms"). Their link to the Execution records is in
E8Action OVERVIEW ("Necessity and price"); what is open there is E8Action's (bridge (b)).

## Postulates: missing implications

For selection on a given E8 lattice, 43 is the least admissible period (`Clock.least_unique_clock`: Paper I serialization, a unique clock, Economy); no gap-bit observer is needed. Open: why the clock must be unique (`UniqueClock`). The following broader questions concern deriving the substrate itself or matching a measurement.

| Intended step | What is needed | Why the current premise is insufficient |
| --- | --- | --- |
| Persistent vacuum -> lattice | Derive an additive discrete address structure and integral quadratic cost from independently specified vacuum constraints | Finite resources or finite descriptions admit many graphs and state spaces; neither forces a lattice or a quadratic cost. |
| Conservation -> theta symmetries | Explain why the vacuum's state enumeration must have the specified T and S transformation laws | Preservation of identity, or even bijective evolution, does not imply modular transformations of a statistical state sum. |
| Persistence -> one time direction | Derive the Lorentzian signature (`DerivedParameters.SignaturePostulate`, `one_time`) from the vacuum's persistence | The signature is a named postulate (PM-1 G); Action and every downstream count (`configDim = (D - q) + 2`) inherit it. |
| Persistence -> minimum rank | Establish the comparison family, cost functional, weights, selection dynamics and why higher ranks are excluded | Survival bias is conditional on hazard and prior assumptions; persistence does not assert global minimization. Even unimodular lattices also exist above rank eight. |
| E8 -> clock/sectors/costs | Derive the physical sector choice, clock interpretation, events, weights, signs, saturation and normalizations | Existence of these objects in E8 does not prove that the vacuum dynamics selects or uses them. |
| Geometric index -> electromagnetic response | Compute the normalized infrared electromagnetic response from that same dynamics; the six terms price a minimal defect (OVERVIEW, "Six terms"); `alpha = 1/Z_geo` is its admittance per cycle | Defining a reciprocal index or assuming the Maxwell matching coefficient does not compute the physical coupling. |

Route for all six: specify the microscopic vacuum state, update, probe and physical operator sectors
without mentioning E8, 43, the six-term expression or the target decimal; then require each
selection theorem to rule out alternatives within that explicitly stated class.

## Review items (2026-12-21)

- **Finite generation (conditional lemma added; `S1_residual` still open).**
  `RequirementMap.finite_generated_of_local_moves` proves that a common finite cost bound on
  elementary move increments, connectivity from `0` under those moves, finite cost sublevels, and
  additive composition force `Module.Finite ℤ M`. `finite_generated_of_PM_local_moves` takes the
  finite-sublevel premise directly from `PMRequirements.finiteness`; `S1_residual_of_local_moves`
  records the exact remaining package and proves `S1_residual` from it. Premise traces before the
  lattice:
  1. **Finite move increments** — sourced (`PMRequirements.finiteness` plus the common bound puts
     all increments in one finite sublevel);
  2. **Common finite cost bound** — open: PM has no pre-lattice locality axiom bounding move cost
     (`Requirements.Postulate.clockSchedule` is gap-only observation);
     `Pillars.toll_excludes_zeno` is a positive *lower* bound on transition duration, not an upper
     bound on move cost; `E8Action.Admission` / `NativePacketUpdate.native_local` (bounded stencil)
     are post-lattice;
  3. **Connectivity under moves** — open: `PMRequirements.causality` is surjectivity of an arbitrary
     update (bijective with Conservation), not one orbit; `Requirements.requirements_not_lattice`
     witnesses a disconnected permutation model with zero cost; `E8Action.DiscreteCausal.ReachN`
     is defined only after the lattice update stencil exists;
  4. **Additive composition** — open: `PMRequirements.step : S → S` has no additive structure
     (`Requirements.requirements_not_lattice`), so `hcompose` is not a PM consequence.
  Reverse witness: the weighted form `Σ (i+1)xᵢ²` on `ℤ^(∞)` has finite cost sublevels
  (`Address.weightedQ_finite_levels`, `weightedQ_finite_cost_levels`) and is not finitely generated
  (`Address.finsupp_not_finite_generated`), but fails bit-addressing
  (`Address.weighted_not_bit_addressed`) and fails the common move-cost bound
  (`Address.weighted_no_common_move_bound`). The old `D_∞` witness also lacks finite sublevels.
  `RequirementMap.S1_residual` remains unproved either way (open conditional package, not a
  contradiction).
- **Unique clock.** Show that inequivalent clock realizations carry an operational cost (an extra
  chart label to communicate, which needs capacity; Reversible Encoding), so Economy selects the
  unique one. Mathematical non-uniqueness alone could be unused freedom.
- **Economy and Closure audit (results in `tools/inhabitability_audit.md` §2).**
  `economy_from_hazard` still leaves candidates' register hazard composition and comparable
  exposure as supplied premises (the main theorem still assumes `Economical`); uniform
  allocations still need the physical transitive group premise on their named sample. Cheap
  transitivity lemmas and the conditional `e8_economical_of_hazard` /
  `least_unique_clock_most_persistent` wrappers were added; remaining items are in the audit
  follow-up below.

## Open premises from the E8 audit

Each row is an unforced choice to eliminate (OVERVIEW, "Premise audit"; SCOPE lines at `97c61b17`).

- **Units · complex history law** (SCOPE Amplitude law). Derive the action of the oriented volume on retained records and the addition and multiplication rules for histories.

- **Uniform/Economy audit follow-up (2026-12-21).** See `tools/inhabitability_audit.md` §2.
  Cheap cases added: `ClosureSymmetry.perm_transitive`, `ImpedanceTerms.shift_transitive`, and
  `Clock.least_unique_clock_most_persistent`; `Vacuum.e8_economical_of_hazard` links the supplied
  hazard package to `Economical e8`. Still open: actual geometric register hazard composition and
  comparable exposure (the main theorem still takes `hmin : Economical`; `economy_from_hazard` has
  no prior caller), and concrete physical symmetry transitivity for the samples used by the
  ChannelShares/SingletReference/part-share/LawSelection applications. The availability-grid
  direction invariance `hd` is not supplied by existing modules; the `D₄` relabelings are not
  transitive (`AvailabilityAudit.d4_relabel_fixes_center`).
