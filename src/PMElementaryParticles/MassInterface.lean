import PMElementaryParticles.MassInterfaceTransmission
import PMElementaryParticles.MassInterfaceCavity
import PMElementaryParticles.MassInterfaceLedger

/-!
# Subsystem C: mass-interface mechanism from Nested Rule 3

MassInterfaceTransmission owns the amplitude and reserve results. With named
coupling readout and admissible zero-reserve matching, unit coupling is derived.
SectorCapacity now takes a general link-budget identification with supplied y;
zero_reserve_depth discharges y=1 here. The dimensional resource conversion,
positive-real interface law, admissibility and zero reserve remain inputs.

MassInterfaceCavity sums coherent zero-extra-phase bounces and repeated leg
loads, keeping amplitude, load ratio, price, leg count and retention separate.
Small single-interface transmission does not force a product-suppressed cavity:
resonant_family has unit amplitude for arbitrarily small positive transmissions.
The product approximation needs a small RETURN factor. The graded two-wall
Hamiltonian and detuning-COST bridge are named tests, not consequences of a
scalar impedance. lightGap's spectral relation is reused, not re-derived.
Gauge-conjugating real coefficients does not reverse reflection; SectorLinks
fixes charge signs only. One impedance reversal changes 1/(1-x) to 1/(1+x)
under the separately named conjugate-orientation test. No up/down tier or mass
is used to select that test, orientation or an actual coupling.

MassInterfaceLedger retains any previous baseline, prices reflected-load
handling and supplied coordination work/savings, and books UNUSED reserve
alongside the paid draw. Their total is the offered reserve, not draw plus
reserve twice. The common event/phase/cell/leg exchange rate is still open.
All dimensions, retention weights, prices and physical identifications remain
symbolic; no comparison or numerical coupling target is introduced.
-/
