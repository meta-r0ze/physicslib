# Particle operational action

## Starting evidence and proposal

Paper II is ../PM-2-Action/paper. Section 3_entropic_lagrangian translates a
local dissipation density into an integral. Section 8_synthesis proposes
exhaustion. The Lean Operators theorem assumes a dimension cutoff and even
fermion count. It does not derive that cutoff from persistence. Use discrete
bookings on admitted updates and keep the continuum reading separate.

| Pillars or rule | Candidate conclusion | Necessary extra data |
|---|---|---|
| Toll and Governor | Positive duration and controlled feedback. For a normalized Hermitian transport the kinetic response starts with t²‖Hv‖²/4 by Main.hermitian_action_response. | Hermitian transport, comparison and toll currency. A capped scalar gain alone gives no H. |
| Capacity and Protocol | MovingRecord requires exchange for coherent moving two-wall records. Demand θ = τ√(ε²+m²) must fit π. | Two-wall family, mode, row m and tick. Capacity bounds the mass and does not choose it. |
| Margin and Map | Positive viable clearance and correction gain restrict admissible histories. | Viable set, disturbance and readout. No independent additive penalty follows. |
| Capacity Partitioning | Local bookings plus disjoint overhead. | Funded allocation, no second whole bill. |
| Reversible Encoding | Relative labels plus the reference recover absolute labels. | Physical metadata and input basis. |
| Impedance Matching | Reflected work lies within reserve. | Source, load and incident current. Zero incident flux cannot measure a coupling. |
| One-reference Protocol | Unitary complement and zero fixed-axis response. | The axis and unitary passage must be admitted. |

Start with the electron. ModeRecord.recordBooking is exact for a mode and
compositeBooking adds line bookings and overhead. Test the normalized
response sin²(θ/2) rather than treating it as θ. Test reconstruction on the
principal interval. Then one node passage and an inverse pair. For a basis
input, test escape probability 4f(1−f)−Im(Ujj)² at comparison flag f.
This could bound a mixing coefficient without selecting its phase.

Geometry candidates are a sharp energy shell on an occupied line and the
WeakField clock evaluated on the service ledger. Test whether the latter
varies with the record. A constant ledger gives no differential redshift.
Handoff attenuation is a route weight. Dressing and running change responses
without supplying a spacetime clock.

Controls in particle_action_tests.py and particle_carrier_tests.py pass.
They distinguish θ from the flag, expose phase aliases outside the principal
interval and give two equal-flag passages with different transfer probabilities.
The coefficient controls vary the aperture, boundary, overlaps, label shift,
conjugation, common scale and neutral mass independently. These are tests of
implication, not alternative predictions or a fit.

## Result

For a finite set of admitted local comparisons, the canonical action is
the CommonResponse.bookedCapacity sum

    S = Σ_t c_t ‖v_t − U_t v_t‖² / 4.

Here t indexes actual comparisons, not necessarily root factors. The
normalization of v matters. Disjoint visits add by booked_capacity_union.
The price c_t is supplied. This law does not require the primitive program
underneath a net comparison. Replacing two comparisons by one net operator
changes the question. The rational inverse pair in particle_action_tests.py
has total flag 2/5 and endpoint flag zero. A physical identification of
this S with all work, a phase integral, or the unique continuum action
is not a consequence of the six necessity predicates. Other positive
comparison tolls on the same execution leave those predicates unchanged.

### Records, in order

1. Toll bounds duration below and Governor limits gain or supplies a cap.
   They alone contain no matrix. For a normalized comparison and Hermitian
   transport Main.hermitian_action_response controls the fourth-order error.
   RowAction.kinetic_response specializes it to every occupied eigenvector
   with the moving dispersion. The coefficient of t² in the flag is
   (ε²+m²)/4. The remainder bound for 4f uses the original radius and
   coefficient. The dispersion and first-order ansatz are additional
   structure. Dirac.dispersion_iff_clifford fixes the algebra in that class.
2. Add Capacity and Protocol. The admitted moving record has demand Eτ
   with E² = ε²+m² and positive E. MovingRecord.null_mode_decoheres rules
   out zero exchange for this moving two-wall protocol with both components
   occupied. Rest cost m and kinetic excess ε²/(E+m) add exactly for m>0.
   They enter inside a single flag. There is no cross-term-free split of
   the exact sine into independent rest and motion tolls.
3. With Margin and Map included, RowAction.shell is an iff for all six
   in this family. At the physical tick the admissible disk is
   ε²+m² ≤ (πΔ)². RestExecution supplies the viable cell, correction and
   feedback for this construction. For an arbitrary persisting active
   execution use AdmittedExecution.six_pillars, a necessity statement.
   AdmittedExecution alone asserts trace agreement, not persistence.
4. Electron first. RowRecord.electron_row gives m=1 in the declared unit.
   The exact T-tick booking is c T ‖v‖² sin²(√(ε²+1)/(2Δ)).
   On [0,π] the normalized flag identifies m² for fixed ε and τ>0.
   It does not select a mass before a response is supplied.
5. CompositeExecution.record_laws applies to muonComposite via
   (muon_persists_iff ...).mpr hw, and linesComposite at n=25 via
   (tau_persists_iff ...).mpr hw. Here hw is persistence of the supplied
   whole. For decays do not assume it forever. The theorem also applies
   to the host of NodeCarrier.node under host persistence. NodeCarrier.linked
   gives the passive whole. The attachment has stationary_pillars and
   VacuumCell.two_pillars only. An arbitrary row whole still needs linkage.
   The accumulated capacity inequality includes part demands and overhead
   once, K2 reconstructs labels given reference metadata, and K3 bounds
   reflected work. The row label group is Fin 5 or Fin 26, distinct from
   the singleton carrier's internal generation coordinates.
6. RowAction.line_action evaluates the five muon coordinates or 26 tau
   lines as Σ_i c T ‖v_i‖² sin²(E_i τ/2) + T overhead with muonBinding
   or tauBinding. The muon minimum of two lines is a capacity count,
   not its five-coordinate decomposition. A's held provision, B's colour
   payload where present and C's boundary prices already enter the row
   ledger. Their identification status is in CoefficientPremises and the
   ParticleConstants OVERVIEW. No separate persisting A/B/C physical
   executions are inferred from these coefficients. MassInterface.amplitude_sq
   and admissible_coupling constrain y given source, load, positive incident
   flux and the amplitude reading. Both lepton composites have zero incident
   flux. Their matching condition gives no current strength.

### One passage and a sequence

NodeLaws.one_class_node fixes the block form conditional on a unitary and
fixed axis. Protocol presence alone does not supply either. For a given
gate U and pre-passage projector ρ, PassageAction.flag_from_ray gives
Tr((1−U)ρ(1−U)†)/4. scheduled evaluates S on a prepared column along
NodeCarrier's exact chronological word. The same projector with the same
gate suffices. A pair of endpoint projectors without the gate does not.
The flag measures displacement against a reference. It is not the Bool
classifier for ray-changing primitive work from NodeAction. Do not sum
over alternative preparations as if they were simultaneous operations.

PassageAction.escape gives the exact deficit from 4f(1−f). The missing
quantity is the imaginary diagonal squared. For diagonal 3/5 and
3/5+4i/5 the basis flags coincide at 1/5 but escape is 16/25 and zero.
Both extend to one-reference unitaries. Hence a scalar basis action
cannot in general be inverted to give mixing. An unconstrained comparison
minimum also allows identity. A mandatory nontrivial current is needed.

### Coefficients in value order

* F1. QuarkAction.crossing_flags gives s13² = 4f(1−f) and
  |Vcb|² = c13² 4g(1−g) for independent basis probes of the declared
  13 and 23 factors. This uses their real diagonals. width_iff and
  boundary_iff isolate exactly w=1 and b=π in the saved-leg envelope
  and unit-aperture series families. Inverting the comparison formulas
  is diagnostic only. Incidence fixes leg count but not the width, series
  identification or ownership of the covering. No coefficient was fitted.
* F3. Equal strengths give zero asymmetry and hence 1/2 in the third-column
  reading. A unique minimizer with exchange-invariant cost gives the bare
  equality for the exchanged pair. Its identification with that column
  is separate. The supplied correction requires (21−π)Wμ=(21+π)Wτ.
  No common wall attenuation produces this from a balanced pair.
* F4/F5. Permuting preparations and observations together preserves the
  sum of basis flags. A family order alone cannot determine the current's
  shift. Complex conjugation preserves the basis flags and reverses J.
  More strongly, set a=s12, b=s23 c13, d=s13 for the supplied PMNS
  angles. With k=|cos δ| from the sum rule, Lean proves d<kab, kad<b,
  kbd<a. The quark removal corner would require equality for one jump.
  Thus even a permutation or cosine sign cannot rescue that literal
  transfer. A different current that changes the three magnitudes or
  the identification of the invariant phase needs its own test.
* F6. The lepton-axis displacement vanishes under every linear transverse
  functional. This removes a correction if the outlet correction has
  this form. A full current can include longitudinal and baseline terms.
  DressingInheritance.global_cancels excludes learning a common scale
  from a ratio. On-axis refresh alone does not calibrate the full current.
* C2/T5. RowAction.mass_family supplies an interval of distinct positive
  masses at fixed motion satisfying all six predicates. It is a control
  family, not an identification of neutrinos with two-wall charged modes.
  Need a neutral exchange operator and its occupied spectrum. Without
  those, even the nearest cheaper final cannot be ranked by energy.

### Operator and geometry audit

PassageAction.bilinear exhausts the dimension-filtered bilinear slots
(mass, derivative, gauge current, scalar coupling). Internal flavour
matrices add no engineering dimension. A mass coefficient supplies one
dimension. The check is compatibility only. An exact finite-step sine
is not a local dimension-four polynomial. Its higher powers cannot be
inserted as unsuppressed extra vertices. E8Action.ClassicalYangMills
already supplies the gauge density under its link and limit hypotheses.
No independent new gauge sector, chiral representation, Yukawa matrix,
scalar potential, curvature action or four-fermion fundamental term is
derived here. The PM-specific principal branch, finite capacity, discrete
bookings and funded overhead remain explicit constraints or costs. No
additional continuum vertex is asserted.

The calendar gives clockSpeed 11/43, index 43/11, g00 = −121/1849,
Φ = −864/1849 under the WeakField dictionary. This applies to the
canonical booked calendar, not an independently measured propagation
speed. It is constant, so differences across identical calendars vanish.
An occupied line instead gives remaining fraction 1−E/(πΔ), strictly
decreasing in ε² at fixed mass (occupied_fraction and occupied_order).
This is a geometry of admissible records and residual capacity. The same
calendar admits different fractions. Neither calculation makes a
record-dependent budget into a universal spacetime metric. A spatial
source, adjacency, clock probe and field response would be needed for
the DiscreteCausal, Continuity, ResponseLaw and CoulombKernel route.
HandoffAdmittance gives conditional probability α^n, hence amplitude
α^(43/2) on the specified route. Dressing multiplies a channel response
and running changes a scale-dependent coefficient. None supplies a clock
comparison between locations.

## Closeout by previous inventory ID

A means settled for the stated action family, B a coefficient problem,
C a named implementation premise, D open for the indicated reason.
Mixed rows separate distinct parts of the original obligation. Commit
57d6eef5 identifies unchanged baseline dependencies.

| Item | Status and remaining input | Commit |
|---|---|---|
| S1 | C internal root timing | d5e32f3c |
| S2 | D physical lift and occupied phase absent from endpoint probabilities | 00b882d4 |
| S3 | D catalogue and companion map needed to name the probe | 57d6eef5 |
| S4 | D invariant colour observation does not imply irrational drift | 57d6eef5 |
| S5 | B stream occupation and boundary holonomy credit | 00b882d4 |
| A0, P1 | A partition inequality, B actual shared overhead and reference load | 4e3b0040 |
| A1, A2, A3, A4, A8 | C inventory, reference quota, ports, width and registration | d5e32f3c |
| A5, P3 | B comparison price c, C physical debt, D surplus selection still needs alternatives or no-spill bound | d5e32f3c |
| A6 | A single-line feasibility, D actual composite occupation needs a state | 0f82d552 |
| A7 | C detector errors, recovery and disposal | d5e32f3c |
| A9 | A scheduled response, C primitive transport clock | 70ca6cf5, d5e32f3c |
| A10, R4, F2 | D actual order changes the run and is not fixed by the calendar | 70ca6cf5 |
| A11, P6 | B channel hazard and transition strength, D cohort admission | 57d6eef5 |
| R1 | D nonzero physical reference and disturbance family still needed | 57d6eef5 |
| R2 | D alternative routing programs and common cost missing | 57d6eef5 |
| R3, P2, P5 | C physical frame word, deadlines, stationary account realization | d5e32f3c |
| I1, I4 | A passive scheduled transport, D actual carrier and reachable grain | 70ca6cf5 |
| I2, P4 | A conditional pillar family, D viable read model and linkage for legacy wholes | 4e3b0040 |
| I3 | A flag observable on pre-ray at fixed gate, C physical inventory | 70ca6cf5, d5e32f3c |
| C1 | D composite boundary displacement requires regulation | 57d6eef5 |
| C2, T5 | B neutral mass eigenvalues, D energy ordering pending them | 1a855f8f |
| C3 | B paid stream map and path credit for light rows | 00b882d4 |
| C4, P7 | B independently funded row corrections, no registration term inferred | 00b882d4 |
| T1 | B hadronic spectral correction and higher orders | 57d6eef5 |
| T2 | B colour scale, perturbative and power coefficients | 57d6eef5 |
| T3, T4 | D colour transition and composite external records absent | 57d6eef5 |
| T6, F9 | B radiative loop amplitude needs a current and kernel | 57d6eef5 |
| T7 | D cited continuum integrals and limit proofs remain separate | 57d6eef5 |
| T8, T9 | B higher-order bounds and third-order integral enclosure | 57d6eef5 |
| F1 | B unit width, covering ownership, series boundary and two probe flags | 1e58dd40 |
| F3 | B wall strength ratio and admissible channels | 5142d7b3 |
| F4 | D physical current in mass frames missing | 5142d7b3 |
| F5 | A direct removal test excluded, D physical lepton phase law | 5142d7b3 |
| F6 | A transverse linear correction zero, B absolute outlet normalization | 5142d7b3 |
| F7 | D physical label and companion admission, C detector | d5e32f3c |
| F8 | A exact escape envelope, B small physical glue flag and diagonal phase | 70ca6cf5 |
| F10 | A both tau readouts retained, no selection | 1d8bea24 |
| F11, F12 | D migration ownership and mixed-file cuts outside this derivation | 57d6eef5 |

## Validation and next root

Python controls 4a38c5c5, e35d9b8e and 916e6b0f passed along with the
earlier carrier controls. Targeted builds covered RecordLaws and
PassageAction. File checks covered RowAction, QuarkAction and LeptonAction.
The level checker reported zero upward edges. No full build or e8p run.
No certified value, top-level README or existing Flavor file location changed.

Next derive a single charged-current probe from the physical input and
output projectors in the mass frames. First compute the two crossing
diagonal responses and their imaginary parts from the interface, without
using the target moduli. Then test whether the same probe distinguishes
the two lepton overlaps. That question bears on F1, F3–F6 and F8 before
any attempt to price a primitive program.
