import HadronConstants.CompositeMasses
import HadronAction.LightContent
import HadronConstants.Content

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
  have hg := E8Substrate.geometricIndex_bounds; have hp := CompositeMasses.pi_b
  unfold CompositeMasses.me E8Substrate.SIUnits.electronMassMeV
  rw [E8Substrate.E8Values.sigma_eq, E8Substrate.E8Values.D_eq, E8Substrate.E8Values.Delta_eq]
  constructor <;> nlinarith [hg.1, hg.2, hp.1, hp.2]

/-- Falsification test only. The default closed neutral coefficients
ignore line content, so applying them to uds copies every neutron
interface term. `kept_row` below shows that one of them has to go.
The light singlet anchor has zero relative spin increment. -/
theorem lambda_default_test :
    row lambda0 = CompositeMasses.neutron + strangeStep := by
  have hq : ¬ Charged lambda0 := by decide +kernel
  have hp : proposed lambda0 = proposed neutron := by
    simp only [proposed, lambda0_closes, neutron_closes, hq, charged_switches.2.1, ↓reduceIte]
  rw [closed_row lambda0_closes, neutron_template, hp]
  simp only [template, hold, covering, rest, reference, boundary,
    lambda0_closes, neutron_closes, hq, charged_switches.2.1, ↓reduceIte,
    lineCost, lineParts_lambda0, lineParts_neutron, Nat.cast_one, Nat.cast_zero]
  ring

/-! ## Which of the neutron's jobs survive in Λ?

Λ is the neutron with one light d replaced by s.

| Job of the neutron | Owner | In Λ |
| --- | --- | --- |
| Cone hold `Δ²` | A composite that closes | Stays (`HadronForm.lambda0_closes`) |
| Covering `−πD` | The one light `ud` pair | Stays: there is one pair in both (`one_light_pair`) |
| Reference `−1/D` | A composite that closes, with three colours | Stays (`shared_jobs`) |
| Position wires and Margin | A neutral whole | Stay (`shared_jobs`), on the readings of the nucleon |
| Content `σ/2` | The second light d (`CompositeTemplate.nucleon_content`) | **Goes.** Λ has one light d, as the proton (`one_light_pair`) |

**The cover does not change** (`same_cover`): s covers both orientations, as d does. That it does is a reading: it can visit both parts of time in one refresh (`ParticleAction.StrangeLine.round`). So the job of the second d is still done. But s moves, and a part that moves carries its cover
in its own line (`HadronForm.cover`; reading `CoveringAtRest`). So this work belongs to the price of s and not to the shared boundary. To keep `σ/2` too would book it twice.

So everything that is left over is the price of the strange part (`kept_row`). The half-step `strangeStep` is a proposal, and `kept_mev` is the row with it. -/

/-- **One light pair.** Λ and the proton have one light d, the neutron has two. Λ and the neutron have one light u. -/
theorem one_light_pair : lightDown lambda0 = lightDown proton ∧ lightDown neutron = lightDown lambda0 + 1 ∧
    lambda0.count (Composite.u 0) = 1 ∧ neutron.count (Composite.u 0) = 1 := by decide +kernel

/-- **To replace d by s changes no cover**, on either orientation. -/
theorem same_cover (t : Bool) : netCover lambda0 t = netCover neutron t := by
  rw [netCover_of_no_excess lambda0_no_excess, netCover_of_no_excess neutron_no_excess]
  simp only [coverSum, lambda0, neutron_slots, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cover_d, cover_s]

/-- The coefficients that stay: those of the neutron without the content of its second d. -/
def kept : ProposedCoefficients := { proposed neutron with content := 0 }

/-- The jobs that both share are equal, term by term. -/
theorem shared_jobs : reference lambda0 = reference neutron ∧ covering lambda0 = covering neutron ∧ binding kept = binding (proposed neutron) := by
  refine ⟨?_, ?_, rfl⟩ <;> simp only [reference, covering, lambda0_closes, neutron_closes]

/-- **What is left is the strange part.** -/
theorem kept_row : row lambda0 kept = CompositeMasses.neutron - (E8Substrate.E8Values.sigma : ℝ) / 2 + strangeStep := by
  have hq : ¬ Charged lambda0 := by decide +kernel
  rw [closed_row lambda0_closes, neutron_template]
  simp only [template, hold, rest, boundary, shared_jobs.1, shared_jobs.2.1, binding, margin, lambda0_closes, neutron_closes, hq, charged_switches.2.1, ↓reduceIte,
    lineCost, lineParts_lambda0, lineParts_neutron, Nat.cast_one, Nat.cast_zero, kept, proposed]
  ring

/-- The row with the proposed half-step, in MeV. -/
theorem kept_mev : (1113.3510 : ℝ) < row lambda0 kept * CompositeMasses.me ∧ row lambda0 kept * CompositeMasses.me < 1113.3511 := by
  rw [kept_row]
  have hn := CompositeMasses.neutron_value
  have hg := E8Substrate.geometricIndex_bounds
  unfold strangeStep CompositeMasses.me E8Substrate.SIUnits.electronMassMeV
  rw [E8Substrate.E8Values.sigma_eq]
  constructor <;> nlinarith [hn.1, hn.2, hg.1, hg.2]

end HadronConstants.HadronTemplate
