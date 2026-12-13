import E8Action.LinkEvolution
import E8Constants.LinkSpectralResponse

/-! The W/Z mass form under the ordinary matrix exponential.
The general evolution proofs live in `E8Action.LinkEvolution`. -/
noncomputable section
namespace E8Constants.LinkMassExponential
open Matrix E8Action.HermitianTransport

/-- The controlled W/Z result now refers to the ordinary matrix exponential. -/
theorem mass_form_exponential (g gp W₁ W₂ W₃ B ε : ℝ)
    (he : |ε| ≤ LinkSpectralResponse.linkRadius g gp W₁ W₂ W₃ B) :
    |E8Action.CommonResponse.nsq (![0,1]-
        NormedSpace.exp (((ε : ℂ)*Complex.I) • LinkMass.theta g gp W₁ W₂ W₃ B)*ᵥ ![0,1])-
      ε^2*((g^2/4)*(W₁^2+W₂^2)+(1/4)*(g*W₃-gp*B)^2)| ≤
      LinkSpectralResponse.linkCoefficient g gp W₁ W₂ W₃ B*ε^4 := by
  have h := LinkSpectralResponse.mass_form_controlled g gp W₁ W₂ W₃ B he
  simpa only [LinkSpectralResponse.linkTransport,E8Action.LinkEvolution.transport_eq_exp] using h

end E8Constants.LinkMassExponential
