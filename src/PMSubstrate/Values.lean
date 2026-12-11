import PMSubstrate.Impedance
import PMSubstrate.PillarValues
import PMSubstrate.Readouts
import PMSubstrate.SIUnits
import PMSubstrate.DerivedParameters
import PMSubstrate.E8Values
import PMSubstrate.GenerationKeys

/-!
# PMSubstrate canonical values

PMSubstrate canonical values. Downstream code and e8p import this module, not the internal
modules. The record entries are the E8Values names; do not read `baseline` fields.
-/

noncomputable section
namespace PMSubstrate.Values

/-! ## E8 record entries -/

export PMSubstrate.E8Values
  (D Delta nu sigma chi RM N intrinsicLoad embeddingLoad substrateLoad overhead
    D_eq Delta_eq nu_eq sigma_eq chi_eq RM_eq N_eq intrinsicLoad_eq embeddingLoad_eq
    substrateLoad_eq overhead_eq)

/-! ## Impedance and pillar terms -/

export PMSubstrate
  (causalCoupling geometricIndex geometricIndex_bounds
    capacityTerm mapTerm protocolTerm governorTerm tollTerm marginTerm
    tollTerm_val marginTerm_val)

/-! ## Readouts -/

export PMSubstrate
  (speedOfLight speedOfLight_value vonKlitzing vonKlitzing_bounds
    planckChargeRatio planckChargeRatio_bounds
    planckChargeAttenuation planckChargeAttenuation_bounds)

/-! ## SI units -/

export PMSubstrate.SIUnits
  (electronMassMeV electronMassGeV electronMassU electronMassMeVRat hbarcMeVFm)

/-! ## Derived and generation -/

export PMSubstrate.Derived (parameters_forced)
export PMSubstrate (Generation)
export PMSubstrate.Generation (card)

end PMSubstrate.Values
