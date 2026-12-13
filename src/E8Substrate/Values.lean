import E8Substrate.Impedance
import E8Substrate.PillarValues
import E8Substrate.Readouts
import E8Substrate.SIUnits
import E8Substrate.DerivedParameters
import E8Substrate.E8Values
import E8Substrate.GenerationKeys

/-!
# E8Substrate canonical values

E8Substrate canonical values. Downstream code and e8p import this module, not the internal
modules. The record entries are the E8Values names; do not read `baseline` fields.
-/

noncomputable section
namespace E8Substrate.Values

/-! ## E8 record entries -/

export E8Substrate.E8Values
  (D Delta nu sigma chi RM N intrinsicLoad embeddingLoad substrateLoad overhead
    D_eq Delta_eq nu_eq sigma_eq chi_eq RM_eq N_eq intrinsicLoad_eq embeddingLoad_eq
    substrateLoad_eq overhead_eq)

/-! ## Impedance and pillar terms -/

export E8Substrate
  (causalCoupling geometricIndex geometricIndex_bounds
    capacityTerm mapTerm protocolTerm governorTerm tollTerm marginTerm
    tollTerm_val marginTerm_val)

/-! ## Readouts -/

export E8Substrate
  (speedOfLight speedOfLight_value vonKlitzing vonKlitzing_bounds
    planckChargeRatio planckChargeRatio_bounds
    planckChargeAttenuation planckChargeAttenuation_bounds)

/-! ## SI units -/

export E8Substrate.SIUnits
  (electronMassMeV electronMassGeV electronMassU electronMassMeVRat hbarcMeVFm)

/-! ## Derived and generation -/

export E8Substrate.Derived (parameters_forced)
export E8Substrate (Generation)
export E8Substrate.Generation (card)

end E8Substrate.Values
