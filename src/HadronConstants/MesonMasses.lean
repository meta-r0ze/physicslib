import ParticleAction.SharedUnits
import HadronConstants.CompositeMasses
import HadronConstants.HadronRest
import E8Substrate.E8Values

/-!
# Meson masses as whole cell budgets

**Status: proposed ledgers (`M`)**, as in `CompositeMasses`: the cell form is proved, the rest
terms are not derived.

`α⁻¹` (`E8Substrate.geometricIndex`) is the six-pillar budget of one substrate cell:
`impedance baseline = Capacity + Map + Protocol + Governor + Toll + Margin`
(`geometricIndex_pillars`). Every meson is

  `mass = n · α⁻¹ + rest`,

with `n = χ` for the pions and `n = σ + χ` for the kaons (`pion0_cells`, `pionPlus_cells`,
`kaon0_cells`, `kaonPlus_cells`) and the rest from `HadronRest`. This repeats the substrate's six named algebraic terms;
it does not construct the meson's own six-pillar dynamics. `n = χ + σℓ` is the
paper's count; the template holds `χ + σℓ/2` cells (`HadronForm.open_hold_eq`) and books the other
`σℓ/2` as the additional proposed strange step (`HadronConstants.strangeStep`). That split is an
accounting identity, not a derivation of a spin credit or its occupation. The masses themselves are defined in `CompositeMasses`.

**Not constituents minus a budget.** The parts' masses do not enter: colour rows are read only as
ratios (FC `ReadoutScale`), so a composite's mass is its own hold (`HadronForm.template`). The
nucleons use a different hold (`Δ²`) instead of whole cell budgets.
-/

noncomputable section
open HadronSubstrate
namespace HadronConstants.MesonMasses
open E8Substrate.E8Values

/-- **`α⁻¹` is the sum of the six pillar terms** of one cell. -/
theorem geometricIndex_pillars : E8Substrate.geometricIndex =
    E8Substrate.capacityTerm E8Substrate.baseline + E8Substrate.mapTerm E8Substrate.baseline +
    E8Substrate.protocolTerm E8Substrate.baseline + E8Substrate.governorTerm E8Substrate.baseline +
    E8Substrate.tollTerm E8Substrate.baseline + E8Substrate.marginTerm E8Substrate.baseline := rfl

theorem pion0_cells : HadronConstants.CompositeMasses.pion0 =
    (chi : ℝ) * E8Substrate.geometricIndex + HadronRest.restPion0.value := by
  rw [HadronRest.restPion0_value]
  rw [HadronRest.chiralLeak_eq]
  unfold HadronConstants.CompositeMasses.pion0 HadronRest.pionTopologicalRest
  simp only [E8Substrate.E8Values.chi_eq, Nat.cast_ofNat]
  ring

theorem pionPlus_cells : HadronConstants.CompositeMasses.pionPlus =
    (chi : ℝ) * E8Substrate.geometricIndex + HadronRest.restPionPlus.value := by
  rw [HadronRest.restPionPlus_value]
  rw [HadronRest.chiralLeak_eq]
  unfold HadronConstants.CompositeMasses.pionPlus HadronRest.pionTopologicalRest
    HadronRest.pionSymmetryShare HadronRest.pionAnchorShare HadronRest.chargeLoadCoeff
  simp only [E8Substrate.E8Values.chi_eq, Nat.cast_ofNat]
  ring

theorem kaon0_cells : HadronConstants.CompositeMasses.kaon0 =
    ((sigma : ℝ) + (chi : ℝ)) * E8Substrate.geometricIndex + HadronRest.restKaon0.value := by
  rw [HadronRest.restKaon0_value]
  rw [HadronRest.kaonDoubleLeak_eq]
  unfold HadronConstants.CompositeMasses.kaon0 HadronRest.kaonSigmaShare
    HadronRest.kaonDSigmaShare
  simp only [E8Substrate.E8Values.chi_eq, Nat.cast_ofNat]
  ring

theorem kaonPlus_cells : HadronConstants.CompositeMasses.kaonPlus =
    ((sigma : ℝ) + (chi : ℝ)) * E8Substrate.geometricIndex + HadronRest.restKaonPlus.value := by
  rw [HadronRest.restKaonPlus_value]
  unfold HadronConstants.CompositeMasses.kaonPlus HadronRest.kaonSigmaShare
    HadronRest.kaonDPiShare HadronRest.kaonOctetShare HadronRest.chargeLoadCoeff
  ring

end HadronConstants.MesonMasses
