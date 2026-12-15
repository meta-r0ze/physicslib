# First transfer at the physical port

## Decision

The substrate results examined do not select physical coherence or its
loss. There is a sharper test than timing a reset. Ask whether the
first two histories reaching the **same final packet** also have the
same accessible residual state. An exported distinction can be lost to
the local observer without a reset. A reversible comparison followed
by its inverse before export need never destroy interference.

In particular, a compulsory pre-return measurement of the companion
does not follow from TickRegistration or from an occupied service slot.
There is an existing address-sensitive writer. It distinguishes these
histories for one intermediate sign only, under the specific attachment
below. An admission of that attachment and an observer boundary are
both missing.

## Same final packet test

Use FirstTransfer's W (weak toggle) and S (inverse triality on the
live root, with matching companion transport). Compare change then stay
against stay then change. This is an interference diagnostic using two
available words, not an assertion that both are fired. In both orders
there are two W and one block of S (one repetition at omitted input
0, two at 2). The final sign, colour, generation, amplitude, companion
and total reflection count agree. The intermediate companion and
prefix lengths differ. The integer test checks both signs, three
colours, both directions and all 64 amplitude/companion index pairs.
There are 768 matches. The same conclusion holds for a matching
diagonal partner transported with the tag.

Thus FirstTransfer.raw rules out a cross term in the active-only
state after discarding the raw companion between visits. It does
not require a separate decoder for every possible joint experiment.
If the packet stays intact the second word itself recombines the tag.
Any control that remembers which word fired must also be included.
The comparison says nothing about the relative complex coefficients
of these histories.

## Where a distinction first becomes available

* MaximinRefresh gives 32 opportunities in 43 ticks. NodeLaws.serviceTime
  orders them. NodeCarrier.gate can be identity and consumes a supplied
  program. No correspondence to primitive lengths follows. In particular
  the first possible duration difference is four versus eight or twelve
  live reflections at the first word boundary, not a tick assignment.
* TickRegistration.registered forms a set of non-refresh typed landings.
  Two landings (away,refresh) still register the away landing. Sampling
  only the final refresh gives zero. Neither count places a physical
  pointer. A return does not retroactively clear a registered history.
* WireSchedule imposes doublet before chargedCurrent. It privileges
  address 0 for the heavy writer. At that address recordExport is
  optional and follows the present heavy consumers. It has no order
  relative to chargedCurrent beyond feasibility. At address 2 the same
  template disallows recordExport. A joint two-address trajectory is
  not defined by independent schedules. Registration, port and admission
  bits are inputs.
* A concrete serial control has quarterTicks=1, short flips, all other
  durations one, no additional admission restriction, horizon 86.
  Static, crossing, position, sector, reference, doublet and current
  start at 1,25,37,38,40,67,68. Export fits at 64 or 69 or is absent.
  All starts use active phases. These are controls for the template,
  not a calibration of the word or a proof that export reads a tag.
* NodeRecord.branch_is_born and Measurement.born give weights for a
  supplied output pointer. PhaseToRecord gives a unitary comparator.
  Neither identifies an intermediate address measurement. An output
  pointer of the final packet alone cannot distinguish this pair.

## What each record says

RecordPortIdentification's candidate rings carry sector and position.
With the same requests, seed and timing, labelRecord alone is identical
for the two intermediate outputs. HeavyFlipControl.writeRecord has
an additional direct guard. On clean bits the actual guarded result is

| Intermediate quark | omitted 0 | omitted 2 | identical records per colour |
|---|---|---|---|
| up | 00 | 00 | 128/128 |
| down | 01 | 00 | 0/128 |

The two bits alone must not be confused with the guard or visit log.
CompanionHeavyFlip.ready_pack on the active bank detects address 0 for
both signs. A retained guard, a presence bit for a conditional export,
or a retained first completion time distinguishes both. If the clean
writer is inverted while its address and sign are still available,
its own distinction disappears. The doublet visit in the template is
before the current and the incoming packet is common to both branches.
Applying a guarded writer to the intermediate packet is an extra premise.

## Receipt, export and the observer

RingReceiver.tick is a permutation. With fixed ring parameters, unequal
full states remain unequal at every common later tick. Equal states stay
equal. BoundaryErasure.ring_boundary_step exports nothing. No finite
irreversible read occurs inside that isolated ring. Nevertheless a
retained distinct ring state suffices to dephase a subsystem if ignored.

For a supplied open exchange, OpenHandoff.receiver_trace places the live
value initially at −j in the record at visit j (one-based). At horizon
N ≥ j it is at record site j−N by export_trace. So a first distinguishing
live input at −j distinguishes the record at j, and after one more visit
is outside the receiver. This gives an exact relative clock. It becomes
locally irreversible only if that line cannot return to the interfering
system. The export source and disposal policy are independent inputs.
No published booking ties j to the first transfer, its decoder or an
exported companion copy. Any incoming traffic is compatible with a
supplied reference (OpenHandoff.any_incoming_trace).

## Reference test

VacuumCell.persists_iff is a service budget. ReferenceClassHop.stationary_iff
is about chiral conserving blocks on the reference wall. Neither states
that the Weyl word is applied globally to the reference. We tested the
more specific shared-register hypothesis using the signed vector axis
on the label factor (SubstrateSchedule.reference_labels fixes the
positive representative), with all eight amplitude indices.

A globally applied S takes every such vector pair out of the vector
class. It cannot fix this reference subspace. Conversely, every quark
live prefix of W then S or S twice avoids those 16 basis states. In
the finite permutation test, suppressing both directions of every
reflection edge incident to that protected set fixes the set pointwise
and leaves every tested quark trajectory unchanged. This is a candidate
guarded permutation, without a physical controller or price. It does
not establish stationarity for an arbitrary reference superposition
outside that set or confine the path to a class.

There is a stronger obstruction on the matching diagonal bank. For
indices 0 and 1 the shift of (frame 1 k, frame 1 k) lands on the
protected vector axis. An injective update fixing that occupied state
cannot also land a different input there. This rules out sharing that
exact protected register for the full bank under pointwise protection.
A separate local bank or an independent role tag can remove the
collision. A role tag left correlated with the branch would itself
reduce coherence. The register identification is a premise.

## Amplitude and CP

The permutation words and schedule do not fix a splitting angle. Even
with a common final environment, the norm-preserving exchange family
in first_transfer_report admits different magnitudes. Equal aperture
sharing, unit length, and the identification of the resulting path
admittance with a quark amplitude are extra readings of HalfTurnAperture.
There is no new s12 or empirical comparison.

If an inaccessible record separates the two histories, their phase
drops out of the reduced probability. A classical mixture at this
stage cannot be substituted for a unitary CKM factor when computing
J. If instead a unitary model sets s12 to zero, its J is zero. The two
claims are different. The coherence of either node route requires its
own residual test. No inference about all CP violation follows.

## Closeout

Initial diagnosis e4cb6574, finite tests 036f791a, Lean and ParticleAction
map and TODO ba1b4e2f. FirstPort.recombine covers arbitrary repeated
shifts. FirstPort.after_consumer goes beyond an untouched writer.
Applying the inverse of writeRecord after controlledFlip restores the
two clean bits, even when the consumer exchanged the wall, because
opposite preserves the signed label. The consumer may still have
changed its wire. The theorem clears no exported copy. This inverse
is a possible local operation, with no scheduled admission inferred.

FirstPort.export_order checks all three schedules directly against
WireSchedule.admissible. FirstPort.bit_visible and exported hold for
all common ring ticks and all positive open visit numbers within the
horizon respectively. The signed-axis prefix guard is a Python control.
The shared destination obstruction is proved in Lean.

Fast validation used the FirstTransfer dependency build, targeted
FirstPort Lean check, first_port_test.py, first_transfer_test.py and
the library level audit with zero upward edges. No full build.
No amplitude, current definition or certified value was changed.

**Next step.** Identify the source of the first outgoing record line
during the intermediate down visit. Test whether it carries the
position bit from the guarded writer or a guard/clock copy before
the inverse. This distinguishes an inaccessible path record from
a reversible local comparison. Check the up control at the same port.
