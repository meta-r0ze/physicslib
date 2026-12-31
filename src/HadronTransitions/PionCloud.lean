import HadronTransitions.PionWidth
import HadronSubstrate.SpinFlavor

/-!
# The nucleon's axial charge: the confined carrier and its pion cloud

`g_A` is the confined carrier's axial charge dressed by its pion cloud, at first order in the
cloud (static source; HadronConstants OVERVIEW).

* **Bare.** `(5/3)⟨Σ_z⟩`: the spin–flavor count `5/3 = 4⟨G³³⟩` (`HadronSubstrate.AxialCount`, `x0 = 5/12`) times
  the single carrier's spin fraction on the `3³` cube, `⟨Σ_z⟩ = 0.826` (`E8Action.ConfinedCarrier`,
  `tools/confined_carrier.py`; `sigmaZ`). `1.377`.
* **Cloud.** The pion couples to each carrier through its on-site spin, the axial current
  (`E8Action.ConfinedAxialCurrent`), with `1/(2f_π)`. At first order,
  `⟨G³³⟩ → ⟨G³³⟩ + κ (Σ_{B,B'} v_{BB'} J_{BB'} − ⟨G³³⟩ Σ_B n_B J_{BB})`, `κ = 8/(3 f_π²)`
  (`f_π` in the `130` MeV convention), with `B, B' ∈ {N, Δ}`:
  - `v_{BB'} = ⟨p↑| Σ_{ia} G^{ia} P_B G³³ P_{B'} G^{ia} |p↑⟩` and `n_B = ⟨p↑| Σ G^{ia} P_B G^{ia} |p↑⟩`,
    exact rationals on the 64 three-carrier states (`vNN`, `vND`, `vDD`, `nN`, `nD`;
    `norm_total`: `n_N + n_Δ = 57/16`, `HadronSubstrate.SpinFlavor.sumG2_proton`; `degenerate_check`: with equal
    denominators the bracket is `−⟨G³³⟩/2`, the double commutator of `SpinFlavor`);
  - `J_{BB'} = (1/4π²) ∫ k⁴ s(k)² / (ω (ω + Δ_B)(ω + Δ_{B'})) dk` (MeV²), `s` the carrier's
    spin form factor, `ω² = k² + m_π²`, `Δ_N = 0`, `Δ_Δ = 9/2` lines `= 310.6` MeV
    (`HadronConstants.SpinFlip.delta_minus_nucleon`).
* **Scale.** The cube spacing is fixed by the proton's charge radius, read as the dressed
  composite's charge radius about its centre of mass (core plus charged cloud):
  `r_ch(a) = 0.841` fm (`CompositeMasses.protonRadius_value`) gives `a = 0.692` fm.

**Inputs and classes.** E8: `f_π = v/1890` (`PionWidth.pionDecayConstantE8`), `m_π`
(`CompositeMasses.pionPlus`), `r_p`, the spin–flavor rationals, and the Δ splitting
`9/2` lines (`SpinFlip.delta_minus_nucleon`). Mathematics, supplied from
`tools/carrier_pion_cloud.py`: `⟨Σ_z⟩` and the three integrals `J` (values of defined finite sums and
integrals over the carrier mode; converged to `±0.1` MeV²). Readings: `r_p` is the dressed
composite's charge radius about its centre of mass; first order in the cloud (probability `0.21`).

**Result.** `gA_bounds`: `1.2842 < g_A < 1.2844`. This is the first order. The least state of the same model with up to four pions has `1.298` at the same radius (`tools/nucleon_cloud_exact.py`).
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

/-- The cloud integrals at `a ≈ 0.692` fm, MeV² (`tools/carrier_pion_cloud.py`). -/
def jNN : ℝ := 613.2
def jND : ℝ := 331.2
def jDD : ℝ := 184.7

/-- The cloud bracket `Σ v J − ⟨G³³⟩ Σ n J`. -/
def bracket : ℝ := vNN * jNN + 2 * vND * jND + vDD * jDD - x0 * (nN * jNN + nD * jDD)

/-- `f_π` in MeV (`130` convention). -/
def fpiMeV : ℝ := PionWidth.pionDecayConstantE8 * CompositeMasses.me

/-- **The dressed axial charge.** -/
def gA : ℝ := 4 * x0 * sigmaZ * (1 + 8 / (3 * fpiMeV ^ 2) / x0 * bracket)

theorem gA_bounds : (1.2842 : ℝ) < gA ∧ gA < 1.2844 := by
  have hF := PionWidth.pionDecayConstantMeV_bounds
  have hFlo : (130.27 : ℝ) < fpiMeV := hF.1
  have hFhi : fpiMeV < 130.28 := hF.2
  have hF0 : fpiMeV ≠ 0 := by linarith
  have hsq1 : (130.27 : ℝ) ^ 2 < fpiMeV ^ 2 := pow_lt_pow_left₀ hFlo (by norm_num) (by norm_num)
  have hsq2 : fpiMeV ^ 2 < (130.28 : ℝ) ^ 2 := pow_lt_pow_left₀ hFhi (by linarith) (by norm_num)
  have hpos : (0 : ℝ) < fpiMeV ^ 2 := by positivity
  set y := 1 / fpiMeV ^ 2 with hy
  have hy1 : 1 / (130.28 : ℝ) ^ 2 < y := one_div_lt_one_div_of_lt hpos hsq2
  have hy2 : y < 1 / (130.27 : ℝ) ^ 2 := one_div_lt_one_div_of_lt (by norm_num) hsq1
  have e : gA = 4 * x0 * sigmaZ + 4 * sigmaZ * (8 / 3) * bracket * y := by
    unfold gA
    rw [hy]
    unfold x0
    field_simp
  rw [e]
  unfold bracket
  unfold x0 sigmaZ vNN vND vDD nN nD jNN jND jDD
  constructor <;> nlinarith [hy1, hy2]

end HadronTransitions.PionCloud
