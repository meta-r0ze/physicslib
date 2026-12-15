# Static inputs and the active Gram

## Down first

Fix colour zero. The static down channel inr (inl (0,1)) has signed
label 3. ControlledGluedRegister.labelIndex gives 3,5,7 over colours.
For static generation 0, GappedGluedCrossing.runGappedCrossing_encode
lands at active generation 2, same label, spin index j+2 modulo four
and unchanged sign. forward_entry gives −conj(y₂) for j=2,3 and zero
otherwise. Generations 1 and 2 land at 0 and 1 with −conj(y₀) and
−conj(y₁). All other forward entries vanish. light_crossing_zero
excludes a direct light path. The alternative triality crossing at
fixed generation is a different word. There is no instruction to add
these words coherently.

For light modes occupied_light_mass gives B cycInv(y) A† per occupied
label. The amplitude from h to i is the sum over g of
B[i,g] conj(A[h,g+1])/y[g]. This is the general answer with supplied
flips. To resolve the paths use the existing stationary reference
choice B = cyc(κR), A† = δI + cyc(k), y nonzero.
ReferenceWallFactorization gives d[i] = κR[i−1]/y[i−1].
DetunedWire.single_wall_class (the class calculation in DetunedWire)
places k[h] at (h+1,h). Write q[h] for an optional right diagonal
weight as in the Flavor overview, unity for the bare wire.
The following are all nonzero candidates, in placed coordinates.

| Static h | Active 0 | Active 1 | Active 2 |
|---|---|---|---|
| 0 | d₀δq₀ | d₁k₀q₀ | 0 |
| 1 | 0 | d₁δq₁ | d₂k₁q₁ |
| 2 | d₀k₂q₂ | 0 | d₂δq₂ |

Thus H=MM† has H[h+1,h]=d[h+1] k[h] conj(d[h] δ) |q[h]|²
and its conjugates. Each pair shares exactly one input. No second
term can cancel it. H[i,i]=|d[i]|² (|δ q[i]|² + |k[i−1] q[i−1]|²).
ReferenceWallRotation.left_gram_entry already proves the bare case.
The reference wall's zero detuning matters. CompositeSchur.composite_expansion
with both detunings present also has the reverse shift. The packet update
alone does not select the two flips.

## Up and the size of the rotation

Labels 2,4,6 have the same table with up coefficients. No sign or
colour changes along these paths. Distinct sector displacements do
not give distinct rates. CarrierFlip.flip_is_mass puts k=−rt/2 in a
Wilson flip of rate t and parameter r. The wall hop t in electron units
is bridge (b). It needs a duration and a map from carrier events to
Hamiltonian rates. Even a common conversion of all k and δ cancels
from the eigenvectors. Relative rates, phases and the identification
of the placed row weights across sectors matter. RowRecord.row_kappa
fixes the mass convention separately.

For simple unperturbed levels λᵢ=|dᵢδqᵢ|², scale k by a formal ε with
δ fixed. In each sector S[i,j]=H₁[i,j]/(λⱼ−λᵢ) off diagonal and zero
on diagonal, where H₁ is the off-diagonal above. In the common ladder
order P=(1,0,2), V=I+ε P†(S_down−S_up)P+O(ε²). The leading J is
ε³ Im(T₁₂ T₂₃ conj(T₁₃)) for T=P†(S_down−S_up)P in family notation.
Exact mixing uses the two orthonormal eigenframes of H ordered by
increasing eigenvalue, conditional on identifying that order with the
mass rows. Degenerate blocks require a separate identification.

There is a constraint on this expansion. OtherWallStationary and
TypedModes.economy_kernel under per-type stationary selection give
δ³=−k₀k₁k₂. The product of the three shifted amplitudes then equals
minus the product of the direct amplitudes, even with both diagonal
dressings. With nonzero direct entries at least one leakage ratio is
at least one. The stationary wire is singular. Thus fixed-δ weak
leakage is a diagnostic away from resonance. It cannot justify a
controlled expansion on the stationary branch. This does not bound
the relative rotation away from zero. Identical sector matrices give
identity for simple spectra. ResonanceLift discusses additive lifting.
No singular value here replaces a charged mass row.

## Controls and interpretation

Exact diagonalization controls use δ=−1, q=1, down d=(2,1,3),
k=(1,1,1). Identical up gives zero angles and J. Changing up d to
(3,1,4) gives (θ12,θ13,θ23)≈(8.4903,0.4452,5.9925) degrees,
J=0. Also changing up k to (i,−i,1) gives (34.6981,7.2670,4.4133)
degrees and J≈−0.000650901. These are algebraic witnesses with
supplied coefficients, never sector predictions. All satisfy the
stationary product. The complex witness tests the general complex
wire, without assuming that the real lazy event produces these phases.

Flavor's aperture, channel share and removal-corner readings supply
angles and a phase constraint. The cyclic support is compatible with
a three-edge event. It does not imply those weights, their ordering
or the corner relation. No equality of the two constructions follows.
Keep the certified route unchanged.

## Leptons

Charged label 1 uses the same three columns with its own coefficients.
Label 0 is annihilated on the static light input by staticFlip.
occupied_light_mass makes every neutral entry zero even for dense
generation flips within the label. All three neutral modes persist.
There is no selected PMNS frame or splitting here. Reopening the
vacancy or mixing signed labels needs a new physical admission.
