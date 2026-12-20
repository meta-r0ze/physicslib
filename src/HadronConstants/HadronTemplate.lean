import HadronConstants.CompositeMasses

/-! # Catalogue specializations of the common row and the partial Λ price. -/

noncomputable section
open HadronSubstrate HadronAction
namespace HadronConstants.HadronTemplate
open Composite HadronForm CompositeTemplate

theorem proton_template :
    CompositeMasses.proton = template proton + rest proton (proposed proton) :=
  closed_row proton_closes _

theorem neutron_template :
    CompositeMasses.neutron = template neutron + rest neutron (proposed neutron) :=
  closed_row neutron_closes _

theorem neutron_minus_proton :
    CompositeMasses.neutron - CompositeMasses.proton =
      rest neutron (proposed neutron) - rest proton (proposed proton) := by
  rw [neutron_template, proton_template]
  simp only [template, hold, covering, neutron_closes, proton_closes, ↓reduceIte,
    lineCost_of_zero lineParts_proton, lineCost_of_zero lineParts_neutron]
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

/-- Falsification test only. The default closed neutral coefficients
ignore line content, so applying them to uds copies every neutron
interface term. No execution theorem requires this extrapolation.
The light singlet anchor has zero relative spin increment. -/
theorem lambda_default_test :
    row lambda0 = CompositeMasses.neutron + strangeStep := by
  have hq : ¬ Charged lambda0 := by decide +kernel
  have hp : proposed lambda0 = proposed neutron := by
    simp [proposed, lambda0_closes, neutron_closes, hq, charged_switches.2.1]
  rw [closed_row lambda0_closes, neutron_template, hp]
  have hcl : (proposed neutron).chargeLoad = 0 := by
    simp [proposed, neutron_closes, charged_switches.2.1]
  simp only [template, hold, covering, rest, reference, boundary,
    lambda0_closes, neutron_closes, hq, charged_switches.2.1, ↓reduceIte,
    lineCost, lineParts_lambda0, lineParts_neutron, Nat.cast_one, Nat.cast_zero,
    hcl, Nat.zero_lt_one, Nat.not_lt_zero, zero_mul, add_zero]
  ring

end HadronConstants.HadronTemplate
