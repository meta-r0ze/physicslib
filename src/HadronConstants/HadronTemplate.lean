import HadronAction.HadronForm
import HadronConstants.HadronRest
import HadronConstants.MesonMasses
import HadronConstants.CompositeMasses
import HadronSubstrate.CausalCone

/-!
# Template plus rest: the proposed ledgers in the composite's form

Each proposed composite ledger equals the composite's template (`HadronAction.HadronForm.template`:
hold plus covering) plus its `HadronRest` row; the kaon identities also book `strangeStep`.
`proton_template`, `neutron_template`, `pionPlus_template`, `pion0_template`, `kaonPlus_template`,
`kaon0_template`. `neutron_minus_proton` is the first derived pair. `lambda0` (`uds`) is the first
composite outside the proposed ledgers (`lambda0_template_mev`: template only, no rest).
-/

noncomputable section

open HadronSubstrate HadronAction
namespace HadronConstants.HadronTemplate
open ParticleAction Catalogue Composite
open HadronSubstrate.Units
open HadronAction.HadronForm

/-- Derived view: the proton's canonical rest. -/
abbrev protonRest : ℝ := HadronRest.restProton.value

/-- Derived view: the neutron's canonical rest. -/
abbrev neutronRest : ℝ := HadronRest.restNeutron.value

theorem proton_template : CompositeMasses.proton = template proton + protonRest := by
  simp only [template, hold, covering, proton_closes, ↓reduceIte, CausalCone.causalCone_eq_sq,
    lineCost_of_zero lineParts_proton, add_zero]
  unfold protonRest
  rw [HadronRest.restProton_value]
  unfold CompositeMasses.proton CompositeMasses.base inverseD HadronRest.protonChargeLoad
  push_cast
  ring

theorem neutron_template : CompositeMasses.neutron = template neutron + neutronRest := by
  simp only [template, hold, covering, neutron_closes, ↓reduceIte, CausalCone.causalCone_eq_sq,
    lineCost_of_zero lineParts_neutron, add_zero]
  unfold neutronRest
  rw [HadronRest.restNeutron_value]
  unfold CompositeMasses.neutron CompositeMasses.base inverseD HadronRest.neutronSymmetry
  push_cast
  ring

theorem neutron_minus_proton :
    CompositeMasses.neutron - CompositeMasses.proton =
        HadronRest.restNeutron.value - HadronRest.restProton.value ∧
      HadronRest.restNeutron.value - HadronRest.restProton.value =
        (E8Substrate.E8Values.sigma : ℝ) / 2 -
          (E8Substrate.E8Values.chi : ℝ) * E8Substrate.tollTerm E8Substrate.baseline +
          (1 / (E8Substrate.E8Values.chi : ℝ) - 1) * E8Substrate.marginTerm E8Substrate.baseline +
            E8Constants.Values.alpha * ((E8Substrate.E8Values.D : ℝ) + 1 / (E8Substrate.E8Values.D : ℝ)) := by
  constructor
  · unfold CompositeMasses.neutron CompositeMasses.proton
    rw [HadronRest.restNeutron_value, HadronRest.restProton_value]
    unfold inverseD HadronRest.neutronSymmetry HadronRest.protonChargeLoad
    ring
  · rw [HadronRest.restNeutron_value, HadronRest.restProton_value]
    unfold inverseD HadronRest.neutronSymmetry HadronRest.protonChargeLoad
    ring

theorem neutron_minus_proton_bounds :
    (2.530988555 : ℝ) < CompositeMasses.neutron - CompositeMasses.proton ∧
      CompositeMasses.neutron - CompositeMasses.proton < 2.530988657 := by
  have hp := CompositeMasses.proton_value
  have hn := CompositeMasses.neutron_value
  constructor <;> nlinarith [hp.1, hp.2, hn.1, hn.2]

theorem neutron_minus_proton_mev_bounds :
    (1.29333249 : ℝ) < (CompositeMasses.neutron - CompositeMasses.proton) * CompositeMasses.me ∧
      (CompositeMasses.neutron - CompositeMasses.proton) * CompositeMasses.me < 1.29333255 := by
  have h := neutron_minus_proton_bounds
  unfold CompositeMasses.me E8Substrate.SIUnits.electronMassMeV
  constructor <;> nlinarith [h.1, h.2]

theorem pionPlus_template :
    CompositeMasses.pionPlus = template pionPlus + HadronRest.restPionPlus.value := by
  unfold template
  rw [MesonMasses.pionPlus_cells, open_hold_eq pionPlus_open, lineCost_of_zero lineParts_pionPlus]
  simp [covering, pionPlus_open]

theorem pion0_template :
    CompositeMasses.pion0 = template pion0 + HadronRest.restPion0.value := by
  unfold template
  rw [MesonMasses.pion0_cells, open_hold_eq pion0_open, lineCost_of_zero lineParts_pion0]
  simp [covering, pion0_open]

theorem kaonPlus_template :
    CompositeMasses.kaonPlus = template kaonPlus + strangeStep + HadronRest.restKaonPlus.value := by
  unfold template strangeStep
  rw [MesonMasses.kaonPlus_cells, open_hold_eq kaonPlus_open]
  simp only [covering, kaonPlus_open, ↓reduceIte, lineCost, lineParts_kaonPlus,
    E8Constants.CarrierDirectionRegister.directions]
  all_goals (push_cast; ring)

theorem kaon0_template :
    CompositeMasses.kaon0 = template kaon0 + strangeStep + HadronRest.restKaon0.value := by
  unfold template strangeStep
  rw [MesonMasses.kaon0_cells, open_hold_eq kaon0_open]
  simp only [covering, kaon0_open, ↓reduceIte, lineCost, lineParts_kaon0,
    E8Constants.CarrierDirectionRegister.directions]
  all_goals (push_cast; ring)

/-! ## Λ: the first composite outside the proposed ledgers

`lambda0` (`uds`) closes (`lambda0_closes`) and has one line part (`lineParts_lambda0`), so its
template is the closed hold plus `σ/2` cells, less the covering: `Δ² + (σ/2)α⁻¹ − πD`.
This template omits the rest; it is not a complete mass derivation. Lambda's light
pair has the nucleon's spin structure, so the common spin term cancels in Lambda
minus N. That cancellation does not remove the reference, boundary or binding.
`SpinFlip.lambda_template_rest` compares the existing nucleon-referenced account
and retains exactly its mean nucleon rest. Deriving Lambda's own rest remains open. -/

theorem lambda0_template :
    template lambda0 = (E8Substrate.E8Values.Delta : ℝ) ^ 2 +
      (E8Substrate.E8Values.sigma : ℝ) / 2 * E8Substrate.geometricIndex -
        Real.pi * (E8Substrate.E8Values.D : ℝ) := by
  unfold template
  rw [closed_hold_eq lambda0_closes, lineParts_lambda0, CausalCone.causalCone_eq_sq]
  simp only [covering, lambda0_closes, ↓reduceIte]
  push_cast
  ring

/-- **Lambda template in MeV**: the certified hold plus covering, with no rest. -/
theorem lambda0_template_mev :
    (1113.47878 : ℝ) < template lambda0 * CompositeMasses.me ∧
      template lambda0 * CompositeMasses.me < 1113.47879 := by
  rw [lambda0_template]
  have hg := CompositeMasses.g_b; have hp := CompositeMasses.pi_b
  unfold CompositeMasses.me E8Substrate.SIUnits.electronMassMeV
  rw [E8Substrate.E8Values.sigma_eq, E8Substrate.E8Values.D_eq, E8Substrate.E8Values.Delta_eq]
  constructor <;> nlinarith [hg.1, hg.2, hp.1, hp.2]

end HadronConstants.HadronTemplate
