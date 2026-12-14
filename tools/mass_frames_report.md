# What survives the mass hop?

## Coordinates and support

Use the placed address g for the three copies of the active doublet.
GenerationIndex.index_table gives the following dictionary.

| g | clock key | omitted packet | occupied classes |
|---|---|---|---|
| 0 | (0,1) | 2 | 0,1 |
| 1 | (1,0) | 0 | 1,2 |
| 2 | (1,1) | 1 | 0,2 |

Within each copy the active quark channel is inl (colour,s), the active
lepton inr (inr (inl s)). Their static partners are inr (inl (colour,s))
and inr (inr (inr s)). The raising entry from s=1 to 0 is δ(gh)
times the colour identity for quarks and δ(gh) for leptons. This combines
PacketCurrent.charged_entries and vacancy_invisible with the copy lift
FlavorCurrent.upstream_raising. The copy identification is explicit.
GenerationIndex.root_survivors leaves two wall incidence conventions.
A bare carrier class cannot serve as g. For a fixed channel the wall class
in EPLabelGen.channelKeyGen_wallClass determines g because each wall acts
by a permutation.

Take a root in MassHop.linkRoots g L R. Adding its internal projection to
the L address gives exactly the R address at g. If the result is also the
R address at h, the wall class forces h=g. Returning within longBranchesC
also uses g. Thus the recorded paths only supply within-key coefficients.
links_follow_sector_links identifies displacements. It supplies no amplitude
between two distinct addresses.

## Down, up, and the current

Read the sum of long branches on each fibre as a distinguishing record,
invariant under packet enumeration. No price or mass scale enters.
MassHop.down_pattern gives (16,0,32) in placed order for every colour.
Thus multiplication by the record has three simple lines. In ladder order
their vectors are e₁,e₀,e₂ and projectors E₁₁,E₀₀,E₂₂. Any row value
m(g) read on the same fibre acts by diag(m). Equal values combine the
corresponding projectors. For up the sums are (28,16,32) by up_pattern.
The same permutation orders both, consistent with tierOf and the least
strict ladders (0,1,2) and (0,2,3). The sum only separates records.

There is already a dynamical test of the identification.
GappedGluedCrossing.paired_light_mass gives the zero-energy Schur block
M = B cycInv(y) A† per signed label for nonzero gap weights. B acts on
the active side. If each flip preserves the resolved hop record, each
is diagonal. Then M[g,h] = w(g) δ(h,g+1) with
w(g) = b(g) conj(a(g+1))/y(g) by diagonal_neutral_mass_entry, whose
matrix statement applies to every label. The active MM† has entries
|w(g)|² δ(g,h) by diagonal_neutral_gram. The cyclic shift is real
structure in the pairing and disappears in the active projectors.

Identifying the Schur generation coordinate with the placed copy and
its singular masses with the corresponding ordered rows is conditional.
MassHop counts a complete return. It does not separately determine A,B
or prove that the two flips preserve its record. Even locality at one
site can allow a generation matrix. For the sharp row reading, with the
node absorbed, CKM = P†P = I in the coordinate convention above. All
three angles vanish, J=0 and the Dirac phase is unobservable. Rephasing
cannot change these conclusions. A different ordering alone gives only
a permutation. Flavor's event rotations use extra passage information.

## Charged and neutral leptons

lepton_pattern gives (16,0,32) and the down lines again. The neutral
displacement agrees with up, but neutrino_unread_by_all and
occupied_light_mass remove the static neutral flip in the occupied
model. The Schur neutral block is zero for every A,B. Its sole spectral
projector is I. VacancyProjection.neutral_zero_after_projection also
exhibits full Hamiltonian zero modes. No PMNS angles or phase are
selected. An arbitrary orthonormal neutral basis gives arbitrary entries
with identical inclusive probability. Retaining the partner with
record-diagonal flips would again give coordinate projectors for simple
weights, hence identity for common order. Neither case generates large
observable angles. No quark removal rule was used.

## Next discriminating test

Resolve one active doublet's actual return into static and active flips
on the same addressed packets. For two different outgoing keys g,h,
compute the inner product of their Schur rows over the *same* static
intermediate states. Nonorthogonality in at least one sector is necessary
for mixing beyond a permutation with simple masses. A shared rotation
also cancels, so test the two active Grams for commutation. For neutral
masses first exhibit an admitted return surviving the vacancy projection.

## Validation and closeout

The construction was committed first in 4ab81674. The comparison in
df540cd3 reads the proved pattern lists before opening either reference
table. The identity result differs from Flavor's CKM event construction
and Values.jarlskog. The common-order neutral extension differs from
PMNS's channel shares and phase rule. The occupied neutral model has
no resolved angles to compare. Both existing routes remain unchanged.

MassFrames.shared_input and exclusive strengthen the test independently
of the flip decomposition. A static column with two active outputs is
necessary for an off-diagonal Gram entry. It is insufficient. Of the
729 ordered pairs of three-component rows over {−1,0,1}, 120 share an
input and cancel exactly. This finite control illustrates interference
and assigns no physical amplitudes.

| Item | Status | Value or missing input | Commit |
|---|---|---|---|
| F1 | Sharp row model excluded as the source of Flavor mixing | CKM I, all angles 0, J=0, phase unobservable | acb15a17, df540cd3 |
| F3 | Open | No wall strength ratio from the unresolved neutral block | acb15a17 |
| F4 | Conditional projectors proved | Ordered lines 1,0,2. Need physical overlap of active rows | acb15a17, aca9460e |
| F5 | Open | No observable neutral phase or lepton phase law | df540cd3 |
| F6 | Open | Projectors supply no absolute outlet normalization | 4ab81674 |
| F8 | Open | Identity overlap fixes neither individual glue flags nor passage phases | 4ab81674 |
| C2 | Occupied model only | Zero Schur block, rank-three zero projector. Physical splittings open | 4ab81674, df540cd3 |

Fast checks passed with `./build.sh lean ParticleConstants.MassFrames`,
`python3 tools/mass_frames_test.py` and `python3 tools/library_level_check.py`
(zero upward edges). No full build was run.

Start next with down and one static input. Trace its allowed active
outputs after projection. If every column is exclusive, repeat for up.
If a column branches, compute the complex row inner product including
all shared columns before assigning a rotation.
