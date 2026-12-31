import HadronTransitions.NeutronContinuum
import HadronTransitions.OpenChannel

/-!
# The decay of the neutron by its six pillars

The system is one transition: a neutron at rest goes over to `p e ν̄`. Each pillar gives one part of the rate.

| Pillar | Its part of the decay | Where |
| --- | --- | --- |
| Margin | It fails, and so there is a decay. The products cost less than the neutron, and those of the proton cost more | `OpenChannel.neutron_open`, `proton_closed`, `neutron_not_held`, `proton_held` |
| Governor | The law is an exponential, from one pulse that loses nothing | `NeutronRate.decays_by` |
| Capacity | The room of the products: the phase integral and the pull of the proton on the electron | `NeutronRate.pulled_is`, `NeutronContinuum.phase_integral` |
| Map | One d is read as a u: `V_ud`, with its dressing | `ChannelMap`, `ParticleTransfer.Values.vud` |
| Toll | The strength of a contact, `G_F`, and the light that goes along. The inner part `Δ_R^V` and the outer part are supplied | `NeutronLight`, `NeutronContinuum.deltaRV` |
| Protocol | How the spins of the nucleon answer: `1 + 3 g_A²` | `PionCloud.gA` |

* `one_number`: **the lifetime times `1 + 3 g_A²` is one number, and it has all pillars but Protocol in it.** `rest_is`: this number is between `5161` and `5166` seconds.
* `reads`: so a lifetime and a value of `g_A` are the same information. An error of `g_A` goes to the lifetime with the factor `6 g²/(1 + 3 g²)`, about `1.7` (`lever`).

So what is left for the neutron is the Protocol of its decay, `g_A`.
-/

noncomputable section
namespace HadronTransitions.NeutronPillars
open NeutronContinuum HadronConstants

/-- The lifetime in seconds for any axial strength `g`, with the other five pillars as they are. -/
def lifetime (g : ℝ) : ℝ := secondsOf (neutronNorm * (1 + 3 * g ^ 2) * neutronRadiativeIntegral)

/-- What the other five pillars give, in seconds. -/
def five : ℝ := secondsOf (neutronNorm * neutronRadiativeIntegral)

theorem with_cloud : lifetime PionCloud.gA = neutronLifetimeContinuumCompleteSeconds := rfl

/-- **One number has all but the axial strength in it.** -/
theorem one_number (g : ℝ) : lifetime g * (1 + 3 * g ^ 2) = five := by
  have h : (1 + 3 * g ^ 2) ≠ 0 := by positivity
  have a : neutronNorm ≠ 0 := by linarith [neutronNorm_bounds.1]
  have b : neutronRadiativeIntegral ≠ 0 := by linarith [neutronRadiativeIntegral_bounds.1]
  have c : E8Constants.Values.fermi 1 ≠ 0 := ParticleAction.Values.fermiME_pos.ne'
  unfold lifetime five secondsOf
  field_simp

theorem rest_is : (5161 : ℝ) < five ∧ five < 5166 := by
  have t := neutronLifetimeContinuumCompleteSeconds_bounds
  have f := axialFactor_bounds
  have e : five = neutronLifetimeContinuumCompleteSeconds * axialFactor := by rw [← one_number PionCloud.gA, with_cloud]; rfl
  rw [e]
  constructor <;> nlinarith [t.1, t.2, f.1, f.2]

/-- **The lifetime and the axial strength are one piece of information.** -/
theorem reads {g T : ℝ} (hT : 0 < T) : lifetime g = T ↔ 3 * g ^ 2 = five / T - 1 := by
  have h : 0 < 1 + 3 * g ^ 2 := by positivity
  have o := one_number g
  constructor
  · intro e
    rw [e] at o
    rw [← o]; field_simp; ring
  · intro e
    have k : T * (1 + 3 * g ^ 2) = five := by
      have : 1 + 3 * g ^ 2 = five / T := by linarith
      rw [this]; field_simp
    exact mul_right_cancel₀ h.ne' (o.trans k.symm)

/-- For a strength between `1.2` and `1.3` the factor is between `1.62` and `1.68`. -/
theorem lever {g : ℝ} (low : 1.2 < g) (high : g < 1.3) : 1.62 < 6 * g ^ 2 / (1 + 3 * g ^ 2) ∧ 6 * g ^ 2 / (1 + 3 * g ^ 2) < 1.68 := by
  have h : 0 < 1 + 3 * g ^ 2 := by positivity
  have a : 1.44 < g ^ 2 := by nlinarith
  have b : g ^ 2 < 1.69 := by nlinarith
  constructor
  · rw [lt_div_iff₀ h]; nlinarith
  · rw [div_lt_iff₀ h]; nlinarith

end HadronTransitions.NeutronPillars
