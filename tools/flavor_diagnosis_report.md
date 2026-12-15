# Flavor diagnosis

## What is actually missing

The active carrier gives exactly the cyclic shift previously sought in
the Flavor TODO. The missing step is the **local return of the rest of
the packet during that transfer**. A weak vertex pairs two signs at
one address. A transfer between two addresses must also account for
the other wall. Reading the active address and moving a whole packet
give different edge classes. A coordinate change cannot execute the
second operation. This is a concrete obstruction to one proposed bridge,
not proof that every possible PM implementation needs the same circuit.

The first three investigations (one_class, reference_selection,
node_density, particle_root and particle_closeout reports) established
support, reference price, shared state and the missing execution order.
The particle_action and charged_current reports expose the loss in
reading only flags or flux. The mass_frames and static_leakage reports
test different flip premises. The latter gives examples of varying
angles, not a proof that arbitrary angles are attainable. All seven
leave the identity of the local transition across the two descriptions
unverified.

## Ranked tests

The controls in flavor_diagnosis_test.py were run before formalization.
The placed chart comes from ChannelVectors.channelCoord and
EPLabelGen.channelCoordGen. The test enumerates both signs, four axes,
both banks and all three placements by integer triality. It computes
the native glue class from parity, without using CKM for the chart.

### 1. H2 refined by H4 — two different addresses

Prediction: the disputed shift could be a physically available local
coordinate. In MassHop ladder order the actual channel vectors give
the following zero-based native classes (glueClass minus one).

| family | placed | active | static | omitted |
|---|---|---|---|---|
| first | 1 | 2 | 1 | 0 |
| second | 0 | 1 | 0 | 2 |
| third | 2 | 0 | 2 | 1 |

For each pair, take the third class. In order 12,13,23 this gives
(0,1,2) on active endpoints, (2,0,1) on static endpoints, (1,2,0)
on omissions. TransferGraph.mode_ends uses the omitted chart. Its
usual quark names agree exactly with the active chart. This explains
where the shift can arise. It does not authorize replacing the argument
of TransferGraph. Every common permutation cancels from the relative
frame. All six relative permutations give only permutation mixing.
The distinct tier increments (1,2,1) and (2,3,1) cannot supply a
continuous angle.

Start with s12. Active classes 2 and 1 avoid reference 0. Their
difference is the vector class. The full packet goes from (2,1) to
(1,0) in (active,static) order. Moving only the first component gives
(1,1), outside the generation inventory. Moving the second as well
requires a class-2 change. The total omitted-label change has class 1.
In particular the vector step cannot be identified with the full
generation change even by adding common glue moves, which conserve
the total label (GenerationLabel.root_move_conserves). This agrees with
GenerationCurrent.no_single_shift_changes. It is essential to specify
whether the physical input is already a reduced active mode or a joint
record. GenerationIndexBridge certifies tables, not that reduction.

A second test asks whether the shortest doubled-coordinate displacement
itself realizes the selected active edge. At fixed colour, squared
lengths from first to second for the three quark colours are (4,4,12)
with sign preserved and (12,12,4) with sign exchanged. Neither gives a
colour-independent minimal hop. This tests the bare displacement only.
A transported update with repair could behave differently. The active
class shift is also present for leptons, so it cannot by itself explain
why their reading would differ.

### 2. H6 — an event and its passive readout have been conflated

Prediction: the same path supports can give different observed
interference. The two-output test traces a common final record and
then orthogonal retained records. The off-diagonal changes from one
to zero in unnormalized units with identical individual path weights.
For a local map sending input h to outputs i with residual vectors
r[i,h], the contribution to the reduced Gram is their inner product
over the same residual space. StaticLeakage.gram_edge is the scalar
case. If the static partner is an input consumed by a Schur map,
one must not trace it again as a spectator. Determine what actually
survives. PM-5 sections 2 and 6 assume a flux, mismatch and impedance
reading. Neither a product cost nor a mass ratio specifies that map.

### 3. H1 — three distinguishable routes, no three independent laws yet

PM-5 abstract and sections 2–4 propose conduction, promotion and jump.
Enumerating (direct?,wall) gives three signatures, forgetting wall
gives two (TransferGraph.three_types and two_types_blind). Use
ReferenceRouting.direct_iff for the reference test. ExchangeAxis
explicitly withdraws the protocol-axis assumption for wire spinors.
ExchangeChirality distinguishes the two other routes. Adjacency by
tier alone fails even for down, where 12 and 23 both have distance one.
For 12 the count 6+8=14 is a channel inventory. The sign exchange
preserves the generation and a finite rotation gives sin(π/14), distinct
from the linear aperture π/14. HalfTurnAperture names the parallel
share and unit length. KronSeries reduces a given network. Neither
supplies a generation-changing execution. The PM-5 lepton probability,
balance and reference sum rule likewise need sector identification
and a resolved neutral spectrum. No evidence requires three new systems.

### 4. H5 — the inverse is not an independent stationarity test

Prediction: Flavor's CKM uniquely determines the wire leakage ratios.
As a negative control putting the CKM entries directly into shifted
over direct ratios fails the stationary product in all six common
orders. A unitary current and a singular pairing are different objects.
For the correct inverse let z be the left null vector of one stationary
wire. In column h, orthogonality gives shifted/direct =
−conj(z[h]/z[h+1]) for nonzero entries. The product is automatically
−1 by telescoping. The test verifies the formula on a wire, then takes
two common frame choices U and D=UV for the same Flavor V. The implied
up magnitudes are (1/2,1,2) and (3,2/3,1/2). Both sectors pass the
product test in both frames. These are necessary null constraints only,
not full factorizations. Even for a fixed M, scaling d by a nonzero
vector a, q by 1/a and k[h] by a[h]/a[h+1] leaves M unchanged when
both dressings are free.

A stronger test uses C(H)=H10 H21 H02. On the stationary wire C is
minus the squared modulus of the product of direct amplitudes. It is
real and nonpositive. In the restricted hypothesis of an aligned up
sector, Hdown=V diag(0,1,x) V† gives |Im C|=|J| x(x−1) for x=2,4
in the numerical control. A single such stationary down wire fails.
This leaves two misaligned wires open. No inverse result is used as
an input to the derivation.

### 5. H4 alone — the left pairing already exists locally

Prediction: the two signs lack a common address. All placed active
sign pairs are antipodes at fixed axis. PacketCurrent.charged_entries
and FlavorCurrent.upstream_raising give the colour and copy identities.
The static sign partner is outside this current. What remains is how
the mass and event maps induce operations on those same active modes.

### 6. H3 — the Gram side checks out

Prediction: a right basis change affects the earlier answer. The test
permutes the static basis, changing M†M and preserving MM† exactly.
GappedGluedCrossing.occupied_light_mass has active rows. Its Hermitian
dilation squared restricts to MM† on those rows. Two stationary controls
give commutator ranks zero and three, with imaginary determinants zero
and 32400. Thus the ansatz itself does not enforce alignment or CP
conservation. In a degenerate block only its projector is determined.
The occupied neutral zero block still supplies no resolved PMNS columns.

## Minimal local test, one angle only

There are two records to follow and one coupling between them. The
active signed carrier carries the Map and Protocol of the weak update.
The companion carries the retained address, with Reversible Encoding
for distinguishability and Capacity Partitioning for any shared slots.
Their local interaction must account for the return and incident flux
by Impedance Matching. These are proposed responsibilities for an
execution test, not three asserted independent subsystems. The whole
only reads the result. The existing mass interface fixes neither the
companion's final state nor its overlap.

Named premise for testing the active reading: a completed first-to-second
quark event induces the active class transfer on a common current
space, restores or accounts for all remaining records and has the
same reduced matrix element for every colour. The pointwise weak
toggle and the bare minimal displacement both fail as implementations.
Until a local word satisfies this test, no aperture is identified with
s12 and no new value or later angle is selected.

## Checked result and next step

Report e9a2298a preceded Lean. The diagnostic controls are in 696fd288.
ParticleAction.Flavor.ActiveAddress (b9ccac29) proves the bank table
from EPLabelGen for every channel, the first-pair routing distinction,
the unique net completion and the colour obstruction. For a single
active carrier plus common glue the required classes are respectively
1 and 2. Applying the carrier first gives (0,1) in active,static
order before glue gives (1,0). Thus the intermediate touches the
reference. These are class equations only. No word, duration or
probability is inferred from them.

ParticleFlavor now asks which reduction licenses the active reading.
ParticleAction tracks the local return. ParticleConstants tracks
which residual records enter the mass-interface overlap. The
certified values, placement, event definitions and mass rows are
unchanged. Validation used the diagnosis Python test, the targeted
Lean check of ParticleAction.Flavor.ActiveAddress and the level audit
(zero upward edges). No full build was run.

**Single next step.** Trace the first down-to-up 1–2 transition through
the actual local return with a tagged companion, then compare the
residual record against the no-change path for each colour. Check
whether the two paths can interfere before pricing the aperture.
