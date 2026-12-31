import HadronTransitions.PionWidth
import HadronSubstrate.SpinFlavor

/-!
# The nucleon's axial charge: the confined carrier and its pion cloud

`g_A` is the confined carrier's axial charge times what its pion cloud leaves of it (static source; HadronConstants OVERVIEW).

* **Bare.** `(5/3)⟨Σ_z⟩`: the spin–flavor count `5/3 = 4⟨G³³⟩` (`HadronSubstrate.AxialCount`, `x0 = 5/12`) times the single carrier's spin fraction on the `3³` cube, `⟨Σ_z⟩ = 0.826`
  (`E8Action.ConfinedCarrier`, `tools/confined_carrier.py`; `sigmaZ`). `1.377`.
* **Cloud.** The pair that leaves is a turn of the hold of a quark, and a hop reads its slope by the spin, with one half (`E8Transitions.WallTurn.slope`, `half`). With the price of a slope this is `1/(2f_π)`. The least state of the nucleon with its pions keeps the part `cloudKeeps`
  of the bare charge. This is the whole cloud and not its first order (`tools/nucleon_cloud_exact.py`): up to four pions, `0.19` of them in the mean. More waves for a pion or more pions change `g_A` by less than `0.001`.
* **Scale.** The cube spacing is fixed by the proton's charge radius, read as the dressed composite's charge radius about its centre of mass (core plus charged cloud): `r_ch(a) = 0.841` fm
  (`CompositeMasses.protonRadius_value`) gives `a = 0.701` fm.
* **The Δ.** Its gap is `9/2` lines `= 310.6` MeV (`HadronConstants.SpinFlip.delta_minus_nucleon`). The cloud pulls the N and the Δ down by nearly the same, so the gap with the cloud and the one without it differ by
  about `7` MeV to second order (`tools/nucleon_cloud_gap.py`). This moves `g_A` by `0.0004`. So the gap is not booked twice here.
* **Counts.** `v_{BB'} = ⟨p↑| Σ_{ia} G^{ia} P_B G³³ P_{B'} G^{ia} |p↑⟩` and `n_B = ⟨p↑| Σ G^{ia} P_B G^{ia} |p↑⟩`, exact on the 64 three-carrier states. `norm_total`: `n_N + n_Δ = 57/16`
  (`HadronSubstrate.SpinFlavor.sumG2_proton`). `degenerate_check`: with equal gaps one pion takes away half of the charge for each unit of the coupling. These are the vertices that the tool uses.

**Inputs and classes.** E8: `f_π = v/1890` (`PionWidth.pionDecayConstantE8`), `m_π` (`CompositeMasses.pionPlus`), `r_p`, the spin–flavor rationals, and the Δ splitting. Mathematics, supplied from the tools: `⟨Σ_z⟩` and `cloudKeeps`,
values of a defined finite model. Reading: `r_p` is the dressed composite's charge radius about its centre of mass.

**Result.** `gA_bounds`: `1.2979 < g_A < 1.2980`.
-/

noncomputable section
open HadronSubstrate HadronConstants
namespace HadronTransitions.PionCloud
open HadronSubstrate

/-- `⟨p↑|G³³|p↑⟩`. -/
def x0 : ℝ := 5 / 12
/-- `⟨p↑|Σ G^{ia} P_N G³³ P_N G^{ia}|p↑⟩`. -/
def vNN : ℝ := 125 / 1728
/-- `⟨p↑|Σ G^{ia} P_N G³³ P_Δ G^{ia}|p↑⟩` (equal to the `Δ N` term). -/
def vND : ℝ := 10 / 27
/-- `⟨p↑|Σ G^{ia} P_Δ G³³ P_Δ G^{ia}|p↑⟩`. -/
def vDD : ℝ := 25 / 54
/-- `⟨p↑|Σ G^{ia} P_N G^{ia}|p↑⟩`. -/
def nN : ℝ := 25 / 16
/-- `⟨p↑|Σ G^{ia} P_Δ G^{ia}|p↑⟩`. -/
def nD : ℝ := 2

theorem norm_total : nN + nD = 57 / 16 := by unfold nN nD; norm_num

/-- With equal denominators the bracket is `−⟨G³³⟩/2`. -/
theorem degenerate_check : vNN + 2 * vND + vDD - x0 * (nN + nD) = -(x0 / 2) := by
  unfold vNN vND vDD x0 nN nD; norm_num

/-- The single carrier's spin fraction on the `3³` cube (`tools/confined_carrier.py`). -/
def sigmaZ : ℝ := 0.826

/-- **The part of the bare axial charge that the whole pion cloud leaves**, at the radius of the proton (`tools/nucleon_cloud_exact.py`). -/
def cloudKeeps : ℝ := 0.9428

/-- `f_π` in MeV (`130` convention). -/
def fpiMeV : ℝ := PionWidth.pionDecayConstantE8 * CompositeMasses.me

/-- **The dressed axial charge.** -/
def gA : ℝ := 4 * x0 * sigmaZ * cloudKeeps

theorem gA_bounds : (1.2979 : ℝ) < gA ∧ gA < 1.2980 := by
  unfold gA x0 sigmaZ cloudKeeps
  constructor <;> norm_num

end HadronTransitions.PionCloud
