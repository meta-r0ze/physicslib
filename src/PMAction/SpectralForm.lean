import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The dressed propagator has a spectral form (bridge task B6 (b))

On a finite substrate the dressed photon's two-point function is a resolvent: a source `v` (the
current acting on the vacuum) and a self-adjoint operator `T` (the substrate's squared mass on the
states the current makes). The response `x` to the source at parameter `z` solves
`z x − T x = v`; the two-point function is `⟪v, x⟫`.

* `resolvent_spectral`: for any such `x`, with `z` off the spectrum,
  `⟪v, x⟫ = Σᵢ |⟪bᵢ, v⟫|² / (z − λᵢ)` over an orthonormal eigenbasis `bᵢ` of `T` (Mathlib's
  spectral theorem, `LinearMap.IsSymmetric.eigenvectorBasis`). The weights `|⟪bᵢ, v⟫|²` are
  nonnegative: a sum of poles with positive residues. This is the Källén–Lehmann form, here a
  finite identity of the substrate.
* `dispersive_rate`: a rate linear in the photon's two-point function (one photon line; with the
  inclusive rate one forward quantity, `InclusiveRate.optical`, this covers the dressed photon's
  real pairs too) is the weighted sum of the rates with one massive pole each:
  `Rate[⟪v, x⟫] = Σᵢ |⟪bᵢ, v⟫|² Rate[1/(z − λᵢ)]`. With `Rate[1/(z − λ)]` the massive-photon rate
  `Gamma1(√λ)` this is the dispersive form `∫ ρ Gamma1` with `ρ = Σᵢ |⟪bᵢ, v⟫|² δ(· − λᵢ)`.

Open: that the substrate's weights tend to the continuum electron-loop density
(`PMElementaryParticlesDecay.RadiativeDispersion.spectralDensity`) as the torus grows.
-/

noncomputable section
namespace PMAction.SpectralForm
open scoped InnerProductSpace ComplexConjugate

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

/-- **The resolvent is a sum of poles with positive residues.** -/
theorem resolvent_spectral {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) {n : ℕ}
    (hn : Module.finrank 𝕜 E = n) (z : 𝕜) (hz : ∀ i, z ≠ (hT.eigenvalues hn i : 𝕜)) (v x : E)
    (hx : z • x - T x = v) :
    ⟪v, x⟫_𝕜 = ∑ i, (‖⟪hT.eigenvectorBasis hn i, v⟫_𝕜‖ : 𝕜) ^ 2 /
      (z - (hT.eigenvalues hn i : 𝕜)) := by
  set b := hT.eigenvectorBasis hn with hb
  have hcoef : ∀ i, ⟪b i, x⟫_𝕜 = ⟪b i, v⟫_𝕜 / (z - (hT.eigenvalues hn i : 𝕜)) := by
    intro i
    have hsub : z - (hT.eigenvalues hn i : 𝕜) ≠ 0 := sub_ne_zero.mpr (hz i)
    have h1 : ⟪b i, v⟫_𝕜 = z * ⟪b i, x⟫_𝕜 - ⟪T (b i), x⟫_𝕜 := by
      rw [← hx, inner_sub_right, inner_smul_right, hT (b i) x]
    rw [hb, hT.apply_eigenvectorBasis hn i, inner_smul_left, RCLike.conj_ofReal, ← hb] at h1
    rw [eq_div_iff hsub, h1]
    ring
  rw [← b.sum_inner_mul_inner v x]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hcoef i, ← inner_conj_symm v (b i), ← mul_div_assoc, RCLike.conj_mul]

/-- **The dispersive form.** A rate linear in the two-point function is the weighted sum of
one-pole rates, with the substrate's spectral weights. -/
theorem dispersive_rate {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) {n : ℕ}
    (hn : Module.finrank 𝕜 E = n) (Rate : (ℝ → 𝕜) →ₗ[𝕜] 𝕜) (z : ℝ → 𝕜)
    (hz : ∀ q i, z q ≠ (hT.eigenvalues hn i : 𝕜)) (v : E) (x : ℝ → E)
    (hx : ∀ q, z q • x q - T (x q) = v) :
    Rate (fun q => ⟪v, x q⟫_𝕜) = ∑ i, (‖⟪hT.eigenvectorBasis hn i, v⟫_𝕜‖ : 𝕜) ^ 2 *
      Rate (fun q => 1 / (z q - (hT.eigenvalues hn i : 𝕜))) := by
  have hfun : (fun q => ⟪v, x q⟫_𝕜) = ∑ i, (‖⟪hT.eigenvectorBasis hn i, v⟫_𝕜‖ : 𝕜) ^ 2 •
      (fun q => 1 / (z q - (hT.eigenvalues hn i : 𝕜))) := by
    funext q
    rw [resolvent_spectral hT hn (z q) (hz q) v (x q) (hx q), Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hfun, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul]

end PMAction.SpectralForm
