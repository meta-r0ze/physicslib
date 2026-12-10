import PMAction.LinkEvolution
import PMConstants.LinkSpectralResponse

/-! The W/Z mass form under the ordinary matrix exponential.
The general evolution proofs live in `PMAction.LinkEvolution`. -/
noncomputable section
namespace PMConstants.LinkMassExponential
open Matrix PMAction.HermitianTransport

/-- The controlled W/Z result now refers to the ordinary matrix exponential. -/
theorem mass_form_exponential (g gp W₁ W₂ W₃ B ε : ℝ)
    (he : |ε| ≤ LinkSpectralResponse.linkRadius g gp W₁ W₂ W₃ B) :
    |PMAction.CommonResponse.nsq (![0,1]-
        NormedSpace.exp (((ε : ℂ)*Complex.I) • LinkMass.theta g gp W₁ W₂ W₃ B)*ᵥ ![0,1])-
      ε^2*((g^2/4)*(W₁^2+W₂^2)+(1/4)*(g*W₃-gp*B)^2)| ≤
      LinkSpectralResponse.linkCoefficient g gp W₁ W₂ W₃ B*ε^4 := by
  have h := LinkSpectralResponse.mass_form_controlled g gp W₁ W₂ W₃ B he
  simpa only [LinkSpectralResponse.linkTransport,PMAction.LinkEvolution.transport_eq_exp] using h

end PMConstants.LinkMassExponential
