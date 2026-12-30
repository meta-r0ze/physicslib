import E8Action.SpinorVertex

/-!
# Cancellation for a specified contracted two-term amplitude

Both terms use the same matrix B and spectral parameter z. An application
with momentum-dependent vertices or contact terms must justify that form.

A fermion line with block Hamiltonian `H(k)` and propagator
`prop H z k = (z − H(k))⁻¹` has the exact Ward identity
`SpinorVertex.propagator_ward`: inserting the contracted vertex
`H(k + q) − H(k)` between two propagators gives their difference.

For tree-level Compton scattering, an incoming photon has momentum `q`, an
outgoing photon has momentum `q'`, and the external fermion momenta are `p`
and `p' = p + q − q'`. The two tree diagrams are

* `s` channel: emit/absorb at intermediate momentum `p + q`;
* `u` channel: emit first, at intermediate momentum `p − q'`.

`comptonAmplitude` is their matrix sum, with `B` the arbitrary other photon
vertex. `compton_ward` proves that contracting the outgoing photon with its
momentum (replacing its finite-difference vertex by `H p' − H(p + q)` or
`H(p − q') − H p`) makes the sum vanish when the external states satisfy
`(z − H p) u = 0` and `v (z − H p') = 0`, and both intermediate propagators
exist (`IsUnit` determinants). This is the tree Compton Ward identity: the
charge flows through the two diagrams and cancels in their sum.

The statement is matrix algebra for any block `H`; the physical identification
of `H` with the substrate wall line and of the external states with native
carriers is the same reading as `SpinorVertex` and `RootFermion`.
-/

noncomputable section
namespace E8Action.Compton
open Matrix E8Action.SpinorVertex E8Action.ConcreteFermion

/-- Tree-level Compton scattering matrix: the sum of the `s`- and `u`-channel
diagrams, with the outgoing photon replaced by its contracted vertex. -/
def comptonAmplitude (H : (Fin 3 → ℝ) → Spin) (z : ℂ) (p q q' : Fin 3 → ℝ)
    (B : Spin) : Spin :=
  (H (p + q - q') - H (p + q)) * prop H z (p + q) * B +
    B * prop H z (p - q') * (H (p - q') - H p)

/-- **Tree Compton Ward identity.** The summed `s`- and `u`-channel diagrams
vanish when the outgoing photon is replaced by its own momentum, for on-shell
external states and invertible intermediate propagators. -/
theorem compton_ward
    (H : (Fin 3 → ℝ) → Spin) (z : ℂ) (p q q' : Fin 3 → ℝ)
    (u v : Fin 4 → ℂ) (B : Spin)
    (hu : (z • (1 : Spin) - H p) *ᵥ u = 0)
    (hv : v ᵥ* (z • (1 : Spin) - H (p + q - q')) = 0)
    (hr : IsUnit (z • (1 : Spin) - H (p + q)).det)
    (hr2 : IsUnit (z • (1 : Spin) - H (p - q')).det) :
    v ⬝ᵥ (comptonAmplitude H z p q q' B *ᵥ u) = 0 := by
  let Dp : Spin := z • (1 : Spin) - H p
  let Dp' : Spin := z • (1 : Spin) - H (p + q - q')
  let Dr : Spin := z • (1 : Spin) - H (p + q)
  let Dr2 : Spin := z • (1 : Spin) - H (p - q')
  let Sr : Spin := prop H z (p + q)
  let Sr2 : Spin := prop H z (p - q')
  have hSr : Dr * Sr = 1 := mul_nonsing_inv Dr hr
  have hSr2 : Sr2 * Dr2 = 1 := nonsing_inv_mul Dr2 hr2
  have hVout : (H (p + q - q') - H (p + q)) * Sr = 1 - Dp' * Sr := by
    have hV : H (p + q - q') - H (p + q) = Dr - Dp' := by
      simp only [Dr, Dp']; abel
    rw [hV, Matrix.sub_mul, hSr]
  have hVin : Sr2 * (H (p - q') - H p) = Sr2 * Dp - 1 := by
    have hV : H (p - q') - H p = Dp - Dr2 := by
      simp only [Dr2, Dp]; abel
    rw [hV, Matrix.mul_sub, hSr2]
  have hVout_row : v ᵥ* ((H (p + q - q') - H (p + q)) * Sr) = v := by
    rw [hVout, Matrix.vecMul_sub, Matrix.vecMul_one]
    rw [← vecMul_vecMul v Dp' Sr]
    have hv' : v ᵥ* Dp' = 0 := hv
    rw [hv', zero_vecMul, sub_zero]
  have hVin_u : (Sr2 * (H (p - q') - H p)) *ᵥ u = -u := by
    rw [hVin, Matrix.sub_mulVec]
    rw [← Matrix.mulVec_mulVec u Sr2 Dp, hu, Matrix.mulVec_zero]
    simp
  have hTerm1 : v ⬝ᵥ (((H (p + q - q') - H (p + q)) * Sr * B) *ᵥ u) =
      v ⬝ᵥ (B *ᵥ u) := by
    rw [← Matrix.mulVec_mulVec u ((H (p + q - q') - H (p + q)) * Sr) B]
    rw [Matrix.dotProduct_mulVec, hVout_row]
  have hTerm2 : v ⬝ᵥ ((B * Sr2 * (H (p - q') - H p)) *ᵥ u) =
      -(v ⬝ᵥ (B *ᵥ u)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec u B (Sr2 * (H (p - q') - H p)),
      hVin_u, Matrix.mulVec_neg]
    simp [dotProduct, Finset.sum_neg_distrib]
  calc
    v ⬝ᵥ (comptonAmplitude H z p q q' B *ᵥ u)
        = v ⬝ᵥ (((H (p + q - q') - H (p + q)) * Sr * B) *ᵥ u) +
          v ⬝ᵥ ((B * Sr2 * (H (p - q') - H p)) *ᵥ u) := by
          unfold comptonAmplitude
          simp only [Matrix.add_mulVec, dotProduct_add]
          rfl
    _ = v ⬝ᵥ (B *ᵥ u) + (-(v ⬝ᵥ (B *ᵥ u))) := by rw [hTerm1, hTerm2]
    _ = 0 := add_neg_cancel _

end E8Action.Compton
