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

- **Finite generation (reopened).** The `ℤ^{(∞)}` and `D_∞` witnesses do not have finite cost
  sublevels (every `eᵢ`, every `e₀ + eᵢ`, costs 1 or 2), so `RequirementMap.S1_residual` is
  unrefuted. Try the PM route: a common cost bound on elementary moves, connectivity under them,
  finitely many move increments (Finiteness) and additive composition give a finite generating
  set. Check whether locality, Toll and reachability supply these before the lattice exists.
- **Unique clock.** Show that inequivalent clock realizations carry an operational cost (an extra
  chart label to communicate, which needs capacity; Reversible Encoding), so Economy selects the
  unique one. Mathematical non-uniqueness alone could be unused freedom.
- **Economy and Closure audit.** `Vacuum.economy_from_hazard` needs the candidates' hazard
  composition and comparable exposure. Every uniform allocation
  (`ClosureSymmetry.invariant_measure_uniform`, `CapacityPartitioning.symmetric_share`) needs the
  substrate's symmetry group to act transitively on the sample it is applied to.

## Open premises from the E8 audit

Each row is an unforced choice to eliminate (OVERVIEW, "Premise audit"; SCOPE lines at `97c61b17`).

- **Units · complex history law** (SCOPE Amplitude law). Derive the action of the oriented volume on retained records and the addition and multiplication rules for histories.
