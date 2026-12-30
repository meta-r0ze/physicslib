import E8Action.VATrace
import E8Action.D4Isotropy
import E8Action.LoopMeasure

/-!
# Coefficient of a specified charged-current contact correction

The four-leg assignment, momentum routing and extraction of the first
logarithm are inputs. The identities below evaluate that prescription.

**The three kinds of photon exchange.**
* Within one bilinear (legs `1,2` or `3,4`): the vertex exchange and the two legs' self-energies
  combine as `Q₁Q₂·(−W) + ½(Q₁² + Q₂²)·W = ½W(Q₁ − Q₂)²` (`ward_combination`). The relative weight
  is no input: on one shell, with the kernel `1/k⁴` for both, the vertex has `+1` (`vertex_weight`) and the self-energy `−1`
  (`LeadingLog.self_energy_weight`), so the vertex is `−W`. `LoopWard.loop_ward` has the same for a contracted insertion. The
  vertex's Dirac factor is the contraction `γ^σγ^μγ_σ = −2γ^μ` (`contraction`).
* Between bilinears, same orientation (legs `1,3` and `2,4`): the loop momentum gives
  `¼ γ^ργ^σΓ ⊗ γ_ργ_σΓ`, and with `Γ = γ^μ(1−γ⁵)` this is `16 Γ ⊗ Γ`.
* Between bilinears, opposite orientation (legs `1,4` and `2,3`): `¼ γ^ργ^σΓ ⊗ Γγ_σγ_ρ = 4 Γ ⊗ Γ`,
  with the opposite sign (one leg's fermion flow is reversed).

The two tensor identities (`16`, `4`) are proved in `ContactFierz` on the 2×2 Weyl blocks of
these matrices (`same_identity'`, `opp_identity`), with the reduction from the 4×4 form to the
blocks in `ContactFierz.triple_blk`.

**Result.** With `W = −1` (in units of `α/4π · ln(M²/μ²)`):
`c = −½(Q₁−Q₂)² − ½(Q₃−Q₄)² − 4(Q₁Q₃ + Q₂Q₄) + (Q₁Q₄ + Q₂Q₃)` (`contactCoefficient`).
* `contact_semileptonic`: for a lepton pair `(−1, 0)` and quarks `(Q, Q − 1)`, `c = 3Q`, which is
  `(3/2)(1 + 2Q̄)` with `Q̄ = (Q₁ + Q₂)/2`. The constant parts cancel exactly.
* `contact_neutron`: with Paper V's carrier charges `2/3`, `−1/3`, `c = 2`.
* `rate_factor`: the rate gets `1 + 2c(α/4π)ln(M²/μ²) = 1 + (3α/4π)(1 + 2Q̄)ln(M²/μ²)`, the form
  `HadronTransitions.ShortDistanceRunning` uses.

**The `¼` is the substrate's.** Averaging the loop momentum's `k^ρk^σ` over directions gives
`¼ δ^{ρσ} k²`. On the substrate the directions are the 24 D₄ link roots, and their second moment
is exactly isotropic (`D4Isotropy.second_moment`), so `4 Σ k_μk_ν = (Σ k²) δ_{μν}`
(`loop_direction_average`): the `¼` follows from the D₄ geometry.

**The normalization.** The unit `(α/4π)·ln(M²/μ²)` is the 4D measure between the two scales
(`LoopMeasure.log_unit`: `|S³|/(2π)⁴ = 1/(8π²)` times `e² = 4πα`). On the substrate it is the D₄
shell of the link Laplacian's kernel, with the cutoff entering only as `a²(M² − μ²)/(24π²)`
(`LeadingLog.leading_log`). The self-energy weight `W = −1` is the contraction `−2` times `½`,
and the `½` is the D₄ direction average of the propagator's first order in the external momentum,
`1 − 2·¼` (`LeadingLog.averaged_propagator`, `LeadingLog.self_energy_weight`).

**The orientation sign.** A photon of loop momentum `k` leaves one leg and enters the other, so
the two legs' propagator numerators carry `η_i k̸` and `−η_j k̸`, with `η = +1` for an outgoing
(`ψ̄`) leg and `−1` for an incoming (`ψ`) leg: the pair's sign is `−η_iη_j` (`orientation_sign`).
Legs `1,3` (both `ψ̄`) and `2,4` (both `ψ`) get `−`; legs `1,4` and `2,3` get `+`. This is the
sign in `sameWeight` and `oppositeWeight` (`weights_from_orientation`).

The shell normalization does not identify the complete charged amplitude.
`rate_factor` retains only the term linear in the amplitude correction.
-/

noncomputable section
namespace E8Action.ContactRunning
open Matrix VATrace

set_option maxHeartbeats 4000000 in
/-- **The vertex contraction.** `Σ_σ η_σ γ^σ γ^μ γ^σ = −2 γ^μ` with Paper II's matrices. -/
theorem contraction (μ : Fin 4) : ∑ σ, η σ • (g σ * g μ * g σ) = (-2 : ℂ) • g μ := by
  fin_cases μ <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [g, η, Fin.sum_univ_four, Matrix.mul_apply, Matrix.sum_apply] <;> norm_num <;> ring

/-- **The direction average from the D₄ roots.** Over the substrate's link directions,
`4 Σ_k k_μ k_ν = (Σ_k |k|²) δ_{μν}`: the loop momentum's `k^ρ k^σ` averages to `¼ |k|² δ^{ρσ}`. -/
theorem loop_direction_average (μ ν : Fin 4) :
    4 * ∑ k ∈ D4Gauge.roots, D4Gauge.vec k μ * D4Gauge.vec k ν =
      (∑ k ∈ D4Gauge.roots, ∑ ρ, D4Gauge.vec k ρ * D4Gauge.vec k ρ) * D4Isotropy.δ μ ν := by
  revert μ ν
  decide +kernel

/-- **The logarithm of the vertex.** In the leading logarithm the two propagators of the vertex are `k̸ γ^μ k̸ / k⁴`. The average of the
directions, `¼` for each (`loop_direction_average`), and the two ends of the photon give `+1` times `γ^μ`. -/
theorem vertex_weight (μ : Fin 4) :
    ∑ σ, η σ • (g σ * ((1 / 4 : ℂ) • ∑ a, η a • (g a * g μ * g a)) * g σ) = g μ := by
  rw [contraction]
  have h := contraction μ
  calc _ = (1 / 4 * (-2) : ℂ) • ∑ σ, η σ • (g σ * g μ * g σ) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        simp only [smul_smul, Matrix.mul_smul, Matrix.smul_mul]
        congr 1; ring
    _ = g μ := by rw [h, smul_smul]; norm_num

/-- Vertex plus self-energies within one bilinear: the Ward-identity combination. -/
theorem ward_combination (Q₁ Q₂ W : ℝ) :
    Q₁ * Q₂ * (-W) + (Q₁ ^ 2 + Q₂ ^ 2) / 2 * W = W / 2 * (Q₁ - Q₂) ^ 2 := by
  ring

/-- Same-orientation and opposite-orientation exchange weights: `¼·16` and `¼·4`, with opposite
signs. -/
def sameWeight : ℝ := -(1 / 4 * 16)
def oppositeWeight : ℝ := 1 / 4 * 4

/-- The sign of a photon exchange between legs with orientations `ηᵢ, ηⱼ` (`+1` for `ψ̄`, `−1`
for `ψ`): the numerators carry `ηᵢ k̸` and `−ηⱼ k̸`. -/
def pairSign (ηi ηj : ℝ) : ℝ := ηi * (-ηj)

theorem orientation_sign (ηi ηj : ℝ) : pairSign ηi ηj = -(ηi * ηj) := by
  unfold pairSign; ring

/-- The two cross-bilinear weights are `pairSign · ¼ · (Dirac factor)`: same orientation
(`η = (1, 1)` or `(−1, −1)`, factor `16`) and opposite orientation (`(1, −1)`, factor `4`). -/
theorem weights_from_orientation :
    sameWeight = pairSign 1 1 * (1 / 4) * 16 ∧ sameWeight = pairSign (-1) (-1) * (1 / 4) * 16 ∧
      oppositeWeight = pairSign 1 (-1) * (1 / 4) * 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [sameWeight, oppositeWeight, pairSign]

/-- The amplitude coefficient, in units of `(α/4π)·ln(M²/μ²)`, with `W = −1`. -/
def contactCoefficient (Q₁ Q₂ Q₃ Q₄ : ℝ) : ℝ :=
  (-1) / 2 * (Q₁ - Q₂) ^ 2 + (-1) / 2 * (Q₃ - Q₄) ^ 2 +
    sameWeight * (Q₁ * Q₃ + Q₂ * Q₄) + oppositeWeight * (Q₁ * Q₄ + Q₂ * Q₃)

/-- **The semileptonic coefficient.** Lepton pair `(−1, 0)`, quark pair `(Q, Q − 1)`:
`c = 3Q = (3/2)(1 + 2Q̄)`. -/
theorem contact_semileptonic (Q : ℝ) :
    contactCoefficient Q (Q - 1) (-1) 0 = 3 / 2 * (1 + 2 * ((Q + (Q - 1)) / 2)) := by
  unfold contactCoefficient sameWeight oppositeWeight
  ring

theorem contact_neutron : contactCoefficient (2 / 3) (-1 / 3) (-1) 0 = 2 := by
  unfold contactCoefficient sameWeight oppositeWeight
  norm_num

/-- The rate factor: twice the amplitude coefficient. -/
theorem rate_factor (α L Q : ℝ) :
    1 + 2 * contactCoefficient Q (Q - 1) (-1) 0 * (α / (4 * Real.pi)) * L =
      1 + 3 * α / (4 * Real.pi) * (1 + 2 * ((Q + (Q - 1)) / 2)) * L := by
  rw [contact_semileptonic]
  ring

end E8Action.ContactRunning
