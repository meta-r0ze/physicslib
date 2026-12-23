import E8Constants.InterfaceResponseLaw
import E8Constants.InterfaceCorrection
import E8Action.D4Gauge

/-! **Simplest isotropic root-sum response candidate.**

This is a candidate, not a derivation of the response law.  At zero momentum every
D₄ root has squared length two, so the isotropic root sum is `24/(q²+2)`.  Its weight is twelve at zero momentum.
-/

noncomputable section
namespace E8Constants.InterfaceSpectralCandidate

open E8Constants E8Action.D4Gauge

/-- Isotropic root-sum response at momentum scale `q²`. -/
def rootSpectralResponse (q2 : ℝ) : ℝ :=
  ∑ _k ∈ roots, 1 / (q2 + 2)

theorem rootSpectralResponse_eq (q2 : ℝ) :
    rootSpectralResponse q2 = 24 / (q2 + 2) := by
  unfold rootSpectralResponse
  rw [Finset.sum_const, roots_card]
  norm_num
  ring

/-- Candidate interface factor `K = 1 + α·Σ`. -/
def Ksub (q2 : ℝ) : ℝ :=
  1 + E8Substrate.causalCoupling * rootSpectralResponse q2

/-- Candidate on-shell correction. -/
def deltaRsub (q2 : ℝ) : ℝ :=
  1 - 1 / Ksub q2

theorem Ksub_zero : Ksub 0 = 1 + 12 * E8Substrate.causalCoupling := by
  unfold Ksub
  rw [rootSpectralResponse_eq]
  norm_num
  ring

/-- The root sum cannot implement the same five-mode rule at the same price. -/
theorem root_sum_ne_five :
    Ksub 0 ≠ InterfaceResponseLaw.interfaceFactor E8Substrate.causalCoupling := by
  rw [Ksub_zero, InterfaceResponseLaw.interfaceFactor_alpha]
  linarith [CertifiedConstants.alpha_bounds.1]

end E8Constants.InterfaceSpectralCandidate
