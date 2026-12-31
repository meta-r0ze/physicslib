import HadronTransfer.PionSpin
import HadronTransfer.NucleonExchange
import HadronTransitions.PionCloud

/-!
# The transfer of a pion between two nucleons, by its six pillars

The system is one transfer: a pair with no colour leaves one nucleon and goes into the other.

| Pillar | Its part of the transfer | Where |
| --- | --- | --- |
| Map | What crosses has no colour, and it has the labels of a pion. One slot changes | `NucleonExchange.crosses_colourless`, `one_slot`, `charge_crosses` |
| Margin | It can not leave for good: a nucleon and a pion cost more than a nucleon | `NucleonExchange.not_open` |
| Capacity | How far it reaches: the length of the pion | `NucleonExchange.as_range`, `range_real` |
| Governor | Two orders in time, and the nucleons are again on their bill after it | `NucleonExchange.crossing` |
| Protocol | How spin and label go together: the nine parts of three quarks are `5/3` of those of one | `PionSpin.nine` |
| Toll | The strength of one step | `strength` |

* `strength`: **the step has no number of its own.** The pair is a turn of the hold of a quark, and its slope is read by the spin (`E8Transitions.WallTurn`), as in the cloud of `HadronTransitions.PionCloud`. So the strength for a nucleon is `g_A` over the decay constant of the pion.
* `strength_is`: with the values of E8 its square over `4π` is between `0.0768` and `0.0771`.

So the transfer waits on the same number as the decay of the neutron (`HadronTransitions.NeutronPillars`): `g_A`.

**Premises.** The pair is a turn of the hold, and the strength is read at a pion of no momentum. The unit is the mass of the charged pion.
-/

noncomputable section
namespace HadronTransfer.VertexStrength
open HadronConstants HadronTransitions.PionCloud

/-- The strength of one step for a nucleon with the axial strength `g`, in units of the mass of the charged pion. The decay constant is in the convention of `130` MeV. -/
def strength (g : ℝ) : ℝ := g * (CompositeMasses.pionPlus * CompositeMasses.me) / (√2 * fpiMeV)

/-- It goes with `g`, and nothing else of the nucleon is in it. -/
theorem only_axial (g h : ℝ) : strength g * h = strength h * g := by unfold strength; ring

theorem strength_is : (0.0768 : ℝ) < strength gA ^ 2 / (4 * Real.pi) ∧ strength gA ^ 2 / (4 * Real.pi) < 0.0771 := by
  obtain ⟨g1, g2⟩ := gA_bounds
  obtain ⟨m1, m2⟩ := CompositeMasses.pionPlus_mev_value
  have F := HadronTransitions.PionWidth.pionDecayConstantMeV_bounds
  have f1 : (130.27 : ℝ) < fpiMeV := F.1
  have f2 : fpiMeV < 130.28 := F.2
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have s : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have e : strength gA ^ 2 / (4 * Real.pi) = (gA * (CompositeMasses.pionPlus * CompositeMasses.me)) ^ 2 / (8 * Real.pi * fpiMeV ^ 2) := by
    unfold strength; rw [div_pow, mul_pow (√2), s, div_div]; congr 1; ring
  set x := gA * (CompositeMasses.pionPlus * CompositeMasses.me)
  have x1 : (181.14 : ℝ) < x := by nlinarith
  have x2 : x < 181.17 := by nlinarith
  have y1 : (130.27 : ℝ) ^ 2 < fpiMeV ^ 2 := by gcongr
  have y2 : fpiMeV ^ 2 < (130.28 : ℝ) ^ 2 := by gcongr
  have z1 : (181.14 : ℝ) ^ 2 < x ^ 2 := by gcongr
  have z2 : x ^ 2 < (181.17 : ℝ) ^ 2 := by gcongr
  have d : 0 < 8 * Real.pi * fpiMeV ^ 2 := by positivity
  rw [e]
  constructor
  · rw [lt_div_iff₀ d]
    have : Real.pi * fpiMeV ^ 2 < 3.1416 * 130.28 ^ 2 := by gcongr
    nlinarith
  · rw [div_lt_iff₀ d]
    have : 3.1415 * (130.27 : ℝ) ^ 2 < Real.pi * fpiMeV ^ 2 := by gcongr
    nlinarith

end HadronTransfer.VertexStrength
