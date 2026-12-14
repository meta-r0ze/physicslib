# Charged-current probe

## Construction before formalization

At one local port let D prepare an incoming mass column, N be the
chronological node operator and U analyze the outgoing mass frame.
Use FlavorCurrent.mixing U (N*D) = U†ND. The incident process supplies
positive power P. Test a generation-independent linear interface with
positive real impedances s,l. Its transmitted amplitude is the existing
MassInterface.amplitude when the transmitted comparison scales as the
Rule 3 power fraction. Test whether any more of the matrix is determined.

The admitted E8 packet representation acts as the weak doublet on the
active lepton and on each active colour. Extract its linear charged
coefficient by subtracting the constant block. Check the static channels
separately with ProtocolInventory. Use the upstream chiral projector and
the existing charged generator. The operator acts locally. Column
projectors and output weights are passive readings, never instructions.

## Evidence

charged_current_probe_tests.py uses independent synthetic controls only.
With P=25, s=1, l=4, reflected power is 9 and transmitted power 16 for
every column of all three examples. Two first gates share comparison
flag 1/5 but their imaginary diagonals are 0 and 4/5. The escape
probabilities differ by 16/25. A second comparison against a calibrated
quarter-turn reference distinguishes them. Rephasing one mass eigenvector
preserves every projector while changing the diagonal. A phase standard
is additional data. The fixed-spectrum freedom of MassMixing suggests
that even perfect power accounting cannot select the two crossing gates.

Test independent gates first, then ordered composition. Use the mass-frame
one-reference hypothesis explicitly. It need not survive different frame
changes at the two ends. For leptons check whether the vacant static
channel can affect a current already zero there. No comparison modulus
or measured value enters these tests.

## What is fixed

The canonical linear generator already exists as PacketTraceForm.weakGen.
There is no need to difference packet updates in the implementation.
PacketCurrent.charged_entries evaluates it on ChargedCurrent.Tp. Active
down to up has coefficient δ by colour. Active charged lepton to neutral
has coefficient one. The static entries vanish. PacketCurrent.vacancy_invisible
proves the stronger operator equality occupied G occupied = G for every
weak generator G. This uses the actual VacancyProjection.occupied and
ProtocolInventory. WireReferenceCost.wall_inventory counts the one-wall
neutral copy. The result concerns the vertex, not propagation around it.

The E8 doublet and packet representation, three generations and the
chiral attachment are cited inputs. WeakCurrentBridge identifies the
spin factor with the left projector in this representation. The factor
is g/√2 multiplying that projector, equivalently g/(2√2) multiplying
1−Γ. Do not count both. The following ledger takes P at the entrance
of the selected generation channel, after any common preparation or
spin normalization. It does not assign g or a flux from a row mass.

For the raising channel D is the down or charged-lepton frame and U is
the up or neutral frame. For neutral input and charged output use the
adjoint, including reversal of transport. N is a local unitary acting
on the incoming generation register. It can be passageRecord of a
NodeCarrier word if the physical service admits those gates. Applying
N here, and assuming scalar transmission on the occupied channels,
are physical hypotheses. CurrentProbe.charged transports D through N
and lifts the existing raising current. In the generation space

    W = U† N D
    y = 2√(s l)/(s+l)
    transmitted amplitude = y W
    branch power = P y² Re Tr[Πout_i N Πin_j N†] = P y² |W_ij|².

The projectors are DensityGrain.columnRays of U and D. Their columns
are spectral states by MassMixing.eigenvector for the associated links.
The trace is a passive local measurement. No whole selects a gate.
MassInterface.coupling_from_response fixes y when a nonnegative field
factor carries the transmitted response of a nonzero comparison.
The identification of this channel with that interface is admitted.
CurrentProbe.flux proves for P,s,l positive that allowed reserve B implies
y ≥ √(1−B/P), and reflected plus summed branch power is P. Zero reserve
forces equality of impedances and y=1. Positive flux alone does not.
CurrentProbe.outlet_range realizes y²=1−r² at s=1−r, l=1+r whenever
0≤r<1 and Pr²≤B. A ratio with shared normalization cannot determine it.

## Two crossing measurements

A column projector does not fix a column phase. The operator W determines
a coherent diagonal only relative to specified frame phases. For one gate
and chosen input j let f be the basis flag, g the basis flag with the
comparison arm multiplied by −i. Then

    z = W_jj = (1−2f) + i(1−2g)
    p = 1−|z|² = 4f(1−f)−(1−2g)².

CrossingProbe.diagonal and transfer_eq prove these equations. The rotated
comparison is a unitary diagnostic, not another fixed-reference passage.
A common reference phase standard is required for the two measurements.
The projectors suffice for probabilities without that phase standard.

For a first crossing A fixing index 1, use j=0. For B fixing index 0,
use j=1. In the conditional chronological order C,A,B with C fixing 2,
the third column powers are p, (1−p)q, (1−p)(1−q), where q is the second
transfer. No real-diagonal assumption is necessary. Thus s13=√p and
|Vcb|=√((1−p)q) in that assignment. QuarkAction.crossing_flags is the
real-diagonal case g=1/2 for each factor. Treating the imaginary parts
as zero from unitarity alone would bias the inference. CurrentProbe.splice
proves intermediate frames cancel in the product. It does not prove that
each mass-frame factor fixes a coordinate. NodeFrame gives the passive
change of coordinates. Neither law selects this order.

### Numbers and scope

Synthetic controls only, all at P=25, s=1, l=4 and reserve 9. Every column
transmits 16 and reflects 9. The diagonal inputs below are determined by
the test gates, not by observed moduli. No measured comparison was used.

| Case | First diagonal, f, Im | Second diagonal, f, Im | s13 | abs Vcb |
|---|---|---|---:|---:|
| A | 3/5, 1/5, 0 | 5/13, 4/13, 0 | 0.800000 | 0.553846 |
| B | 5/13, 4/13, 0 | 3/5, 1/5, 0 | 0.923077 | 0.307692 |
| C | (3+4i)/5, 1/5, 4/5 | 3/5, 1/5, 0 | 0 | 0.800000 |

The sharp joint region for the unrestricted pair is the nonnegative
quarter unit disk. Each complement may be an independent real rotation
with angle between zero and π/2. Each transfer then sweeps [0,1], and
the second power sweeps [0,1−p]. The diagonal may also carry phase.
These are allowed ranges, not an assertion that every gate is physically
realized. No unique numerical prediction follows.

There is a second independent obstruction even if N is given.
CurrentProbe.freedom holds U, N and the incoming spectrum fixed. For
every unitary W, D=N†UW gives an incoming Hermitian link with that
spectrum and the stated W. This varies the physical link. It is not
a rephasing of one fixed nondegenerate operator. Positive flux and the
total power ledger hold throughout this family.

## Leptons and glue

The same projected probe distinguishes unequal prepared overlaps.
CurrentProbe.overlap removes the common power factor. When the two
charged outputs are assigned to rows 1 and 2 of the conditional third
column and p≠1, the asymmetry is 2q−1. Selecting these labels requires
the actual mass frames and the appropriate lowering direction. A shared
factor cannot yield the unequal overlaps required by LeptonAction.share_iff.
A missing static neutral copy does not change the bare generator. External
wall wavefunctions or an intervening wall-dependent transport could
still differ. No such transport was chosen.

ProbeLimits.conjugate_probe preserves all ordinary basis flags and branch
weights and negates the CP quartet. LeptonAction.removal_excluded already
excludes the direct quark removal assignment. Determining an oriented
complex current needs a physical interference reference. ProbeLimits.flag_ambiguity
also gives a one-reference pair with exactly the same flag 1/2 and
escape probabilities zero and one. F8 therefore requires an independently
small flag or control of the imaginary diagonal in the relevant sector.

## Closeout

| Item | Status | Values or remaining input | Commit |
|---|---|---|---|
| F1 | Conditional extraction closed, numerical selection open | Four coherent settings give p and q. Need oriented preparations and the two independently derived gate responses. The synthetic values above are inequivalent at equal power. | 1c07f914, 3bc89194 |
| F3 | Common transmission cancels | 2q−1 for the stated assignment. A balanced pair gives zero. Static vacancy alone changes the generator by zero. Need unequal prepared overlaps. | 139dde11, 1c07f914 |
| F4 | Frame non-selection proved | All unitary currents at fixed node, output frame and incoming spectrum. Need sector links in common coordinates. | 3bc89194 |
| F5 | Ordinary probe insufficient | Same weights permit J and −J. Need oriented interference and a lepton event identification. | e91b3faf |
| F6 | Conditional normalization only | y²=1−r², unity for zero reserve at positive flux. Need the actual mismatch and outlet identification. | 3bc89194 |
| F8 | No small universal bound | A single flag of 1/2 allows both 0 and 1 escape. Need a local response bound or phase-sensitive diagonal. | e91b3faf, 1c07f914 |

The next root is the relative spectral projectors of the two sector
links in the same packet basis. Begin with one nondegenerate charged
pair. Derive the two link operators from local update and boundary
conditions and check their spectral subspaces against the already
admitted rows. Compute the overlap after one fixed-axis gate before
introducing phase conventions. For a degenerate eigenspace use its full
projector unless an independent record resolves the degeneracy. A
phase-sensitive preparation is a separate requirement for a CP test.

Validation used the three Python controls charged_current_probe_tests,
particle_action_tests and particle_carrier_tests, a targeted build of
ParticleAction.CrossingProbe and individual Lean checks of PacketCurrent,
CurrentProbe and ProbeLimits. The level check returned zero upward edges.
No certified values, experimental files or existing module paths changed.
