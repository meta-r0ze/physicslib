# First quark transfer and companion return

## Decision

With the companion retained as a separate tagged history and only the
active output observed, the change and no-change residuals have overlap
**zero** for every colour, in both directions. The packet as a whole
can still be coherent. A local, reversible decoder can make the residual
overlap **one** if it is actually executed before the companion is lost.
Neither a passive trace nor a common unitary on the companion alone does
that. The existing packet geometry does not establish that decoder as
part of the charged current. No nonzero coherent s12 follows.

## Addresses and allowed moves

Use omitted native g, not the placed index. ActiveAddress.bank_class
and ExchangeConventions.indexTransport put the first two rows at g=0,2.
The active,static pairs are (2,1) and (1,0). InCycleEvent.runSelected
exchanges g=2,1 and fixes g=0. Applying that selector unchanged would
test a different pair. Use its existing words at the actual endpoints.

There is an exact obstruction for arbitrary compositions of the
pointwise weak toggle, common glue translations and single-wall vector
translations. The total glue sum can change only by zero or the vector
class. The required change is class 1. The finite closure test even
allows invalid intermediate pairs. Thus there is no return in that
alphabet. A reference-class hop between isolated active endpoints
does not implement the full change.

E8 also has Weyl reflections on a *glued root*. Their two factors
are label and amplitude, not the live and companion carriers. The
following existing construction acts on both records separately.
There is no contradiction with GenerationLabel.root_move_conserves.

## Constructive endpoint test

Use CompanionHeavyFlip.pack with an active quark, signed amplitude
index a and companion index k. Supply the active bank as in the tagged
event. The weak word W is InCycleEvent.runLabelAntipode. The shift S is
runGenerationShift, the four reflections (1,6,6), (2,6,6), (1,6,1),
(2,6,1) in application order. By generation_shift_encode it subtracts
one from g. On a companion the same inverse triality T² transports
frame x k to frame (x−1) k. It can be run on a supplied diagonal
glued pair (v,v) with S, retaining both copies. The matching carrier
is a preparation premise, never a free copy of a quantum state.

| g in | no change | change on live | companion transport | g out |
|---|---|---|---|---|
| 0 | W | W then S | T², class 1 to 0 | 2 |
| 2 | W | W then S twice | T² twice, class 0 to 1 | 0 |

The number of shifts is determined locally by the incoming class on
each part in the active sector. A synchronized firing is supplied.
Both words preserve colour, a and k and exchange the weak sign. They
are permutations on the specified packet states. Their unit entries
give colour-independent conditional routing, not a relative firing
amplitude. The stay branch also toggles the sign.

The integer reflection test covers 2 directions × 3 colours × 2 signs
× 8 amplitudes × 8 companion indices. In all 768 cases the endpoint
matches. During S every tested live trajectory visits class 0 or a
pure root. For g=0 the pure counts per colour over 16 sign/amplitude
inputs are 2,2,6. For g=2 they are 4,4,12. A class visit alone does
not prove excitation of the reference state. An endpoint permutation
does not certify maintenance or equal dynamical phases either.
Pure D4 and vector-glued root reflections alone are signed coordinate
swaps. For each direction the target's first amplitude coordinate over
all inputs is absent from the signed source columns. No fixed word in
that smaller reflection set implements this exact amplitude-preserving
map. Controlled programs and alternative amplitude transports are
outside this last test.

## Passive whole and refinement

For the fixed active change word each part can update from its own
class. On valid inputs the generation readout is GenerationHistory.third.
The next generation is the exchange of 0 and 2, independent of colour,
sign, a and k. The stay word induces identity. Each is lumpable.
With both bank orientations allowed and static idle, g alone fails.
Iterating the selected exchange gives five futures, 000, 020, 111,
202 and 222 for the first three observations. They repeat with period
dividing two. Present and next suffice and are minimal by future_minimal.
The same diagnostic applies to a persistent change/stay control. It
does not assume an independently reselected control at each tick.

InducedWhole is applied to the local event at completed word boundaries.
CompositeExecution.ofCoarse requires componentwise jointTick plus
admitted parts, a physical read model and a trace. A live-controlled
decoder cannot be hidden in that product tick. It requires a local
interaction or a shared control in the part states. No global controller
or fictitious pillar fields are introduced.

## Residual test and nested rules

The active Map and Protocol fix the sign change and colour. The weak
toggle alone has zero label change. Reversible Encoding keeps k distinct.
The class plus k uses 16 possible companion tags across these two
active addresses. With the live output available, eight residual tags
suffice and are necessary for arbitrary k at fixed live output.
Capacity Partitioning has to supply the register, any diagonal partner
and control slots. Counting states does not establish a paid schedule.

In the discrete carrier basis the raw residual for g=0 is frame 1 k
on stay versus frame 0 k on change. For g=2 the roles reverse.
These are orthogonal for all k, including distinct k on the two paths.
This is a basis-state inner product, not the Euclidean dot product of
two lattice weights. If a record has leaked, tracing it suppresses the
corresponding interference term. This conclusion concerns this pair
of histories only. It is not a global prohibition of CP violation.

A constructive alternative is to use the outgoing live class locally.
For live class 2 apply T² to the class-1 companion, for live class 1
leave its class-0 companion alone. Both end at frame 0 k. The control
is the output carrier itself. With the live record retained the inverse
exists. This is a decoded representation, no longer the original packet
pair. Any matching partner or timing record must also be returned.
GenerationHistory.isometry explains why coherent joint decoding and
discarding the raw tag have different consequences.

Impedance Matching can constrain flux once a local port is supplied.
Both residual tests have identical branch norms. Power therefore does
not select one test, or a firing probability or relative phase. The
missing physical premise is the actual output interface, including
whether a companion return occurs before any irreversible record and
which local event drives the two branches. HalfTurnAperture's share
is not tested as a predicted amplitude. The condition for pricing
s12 and proceeding to the two node angles was not met.

## Verification and conditional amplitude

The report was committed first (56e6d473), followed by the integer
word controls (e9194778) and the Lean construction (0f728620).
FirstTransfer.linked applies ofCoarse to the two admitted parts with
class transpositions (2 1) and (1 0). Their omitted-label identity
extends to the entire product algebraically. Only valid active pairs
are physical inputs to that word. The proof does not assume that
the decoder is a componentwise operation.

Even if the decoder executes cleanly, removing the common sign flip
and restored k leaves identity and exchange X on the two outputs.
Since X†=X and X²=I, sqrt(1−t²) I + i t X preserves norm for every
real |t|≤1. The controls t=1/3 and 2/3 both work and differ from
π/14. These are counterexamples to amplitude selection by the word
and norm alone, not proposed rates. No measured input was used.

The targeted Lean check of ParticleAction.Flavor.FirstTransfer,
first_transfer_test.py, flavor_diagnosis_test.py and the library level
audit passed with zero upward edges. No full build was run.
The next test is to locate the first irreversible read of the companion,
its diagonal partner or a timing record in the physical port schedule,
and establish whether the controlled return precedes it.
