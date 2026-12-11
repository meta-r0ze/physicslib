import PMHadrons.HadronForm
import PMHadrons.NucleonLedger
import PMAction.PairSubRecord
import PMHadrons.MagneticShare

/-!
# The light hadron spectrum from the pair spin price

PMAction `PairSubRecord`: a pair's spin pattern is priced per unit `σᵢ·σⱼ` at one line per colour
state over four (`unitPrice`): `3/4` line in a baryon (two quarks, 3 colour states), `9/4` line in
a meson (quark and antiquark, 9), each part scaled by its light-to-own mass ratio. A spin-0 pair
(`−3` units) is credited, an aligned pair (`+1`) pays. One line is `πΔ` electron masses (`line`);
`r = m_l/m_s` (`strangeRatio`), with the light part `(m_p + m_n)/6` and the strange part
`MagneticShare.strangeShare`, which is the light part plus the closed line-part cost
`(σ/2)α⁻¹` (`strangeStep`, HadronForm `lineCost`).

A hadron is then the nucleon (or the pion) plus `strangeStep` per strange part plus the change in
its spin price. The `σᵢ·σⱼ` totals by pair type (light–light, light–strange, strange–strange;
`PairSpin` with the spin–flavor weights): N `(−3, 0, 0)`, Λ `(−3, 0, 0)`, Σ `(1, −4, 0)`,
Ξ `(0, −4, 1)`, Δ `(3, 0, 0)`, Σ* `(1, 2, 0)`, Ξ* `(0, 2, 1)`, Ω `(0, 0, 3)`; π `(−3, 0, 0)`,
ρ `(1, 0, 0)`, K `(0, −3, 0)`, K* `(0, 1, 0)`, φ `(0, 0, 1)`.

Comparison (`tools/pair_spin_flip.py`, MeV; from the nucleon and the pion, no fitted input):

| Hadron | Predicted | Data | |
| --- | --- | --- | --- |
| Λ | `1114.0` | `1115.7` | −0.15% |
| Σ | `1188.3` | `1193.2` | −0.41% |
| Ξ | `1332.9` | `1318.3` | +1.11% |
| Δ | `1249.6` | `1232` (BW) | +1.42% |
| Σ* | `1387.5` | `1384.6` | +0.21% |
| Ξ* | `1532.1` | `1533.4` | −0.09% |
| Ω | `1683.3` | `1672.5` | +0.65% |
| ρ | `759.3` | `775.3` | −2.1% |
| K | `480.2` | `495.6` | −3.1% |
| K* | `878.7` | `893.6` | −1.7% |
| φ | `1018.0` | `1019.5` | −0.14% |

Spin steps within one content (flips only): `Σ_Q − Λ_Q` 3 lines (`207.1`; `Σ_b − Λ_b` `206.5`,
`Σ_c − Λ_c` `210.5`), Δ − N `9/2`, Σ − Λ `3(1 − r)`, Σ* − Σ and Ξ* − Ξ `(9/2) r`, K* − K `9 r`
(`398.4`; `398.0`), ρ − π `9`. The pion is the light pseudoscalar and runs light, so the meson rows
from it sit 2–3% low (from ρ instead, K* is `+0.1%`).
-/

noncomputable section
namespace PMHadrons.SpinFlip
open PMAction.PairSubRecord

/-- One line, `πΔ` electron masses. -/
def line : ℝ := Real.pi * (PMSubstrate.E8Values.Delta : ℝ)

/-- The light part, `(m_p + m_n)/6`. -/
def lightPart : ℝ := (CompositeMasses.proton + CompositeMasses.neutron) / 6

/-- `r = m_l/m_s`. -/
def strangeRatio : ℝ := lightPart / MagneticShare.strangeShare

/-- The strange part's step over the light part, `(σ/2)α⁻¹`. -/
def strangeStep : ℝ := (PMSubstrate.E8Values.sigma : ℝ) / 2 * PMSubstrate.geometricIndex

theorem strangeShare_eq : MagneticShare.strangeShare = lightPart + strangeStep := rfl

/-- **A baryon's spin price**: `σᵢ·σⱼ` totals by pair type, `3/4` line per light unit. -/
def baryonSpin (a b c : ℚ) : ℝ :=
  unitPrice quarkPairStates line 1 1 * ((a : ℝ) + (b : ℝ) * strangeRatio + (c : ℝ) * strangeRatio ^ 2)

/-- **A meson's spin price**: `9/4` line per light unit. -/
def mesonSpin (a b c : ℚ) : ℝ :=
  unitPrice quarkAntiquarkPairStates line 1 1 *
    ((a : ℝ) + (b : ℝ) * strangeRatio + (c : ℝ) * strangeRatio ^ 2)

theorem baryon_unit : unitPrice quarkPairStates line 1 1 = 3 / 4 * line := by
  unfold unitPrice; rw [quarkPairStates_eq]; push_cast; ring

theorem meson_unit : unitPrice quarkAntiquarkPairStates line 1 1 = 9 / 4 * line := by
  unfold unitPrice; rw [quarkAntiquarkPairStates_eq]; push_cast; ring

/-- The nucleon, isospin mean. -/
def nucleon : ℝ := (CompositeMasses.proton + CompositeMasses.neutron) / 2

/-- **A baryon from the nucleon**: `ns` strange parts and spin totals `(a, b, c)`. -/
def baryon (a b c : ℚ) (ns : ℕ) : ℝ := nucleon + ns * strangeStep + baryonSpin a b c - baryonSpin (-3) 0 0

/-- The pion, isospin mean. -/
def pion : ℝ := (2 * CompositeMasses.pionPlus + CompositeMasses.pion0) / 3

/-- **A meson from the pion.** -/
def meson (a b c : ℚ) (ns : ℕ) : ℝ := pion + ns * strangeStep + mesonSpin a b c - mesonSpin (-3) 0 0

/-! ## The baryons -/

theorem lambda_eq : baryon (-3) 0 0 1 = nucleon + strangeStep := by
  simp only [baryon]; push_cast; ring

/-! ## Lambda: cancellation does not select the absolute rest
`lambda_eq` cancels the common spin price in Lambda minus N. It does not
cancel the reference, boundary or binding already in the nucleon anchor.
`lambda_template_rest` compares that existing spin-step account with the
hold-plus-covering template. The difference is exactly the mean nucleon
rest. `lambda_rest_systems` locates it in the existing nested-system rows.
This is an identity between supplied accounts, not a derivation that Lambda
inherits those rows. In particular, Lambda and the nucleon need not have the
same content, electromagnetic boundary response or binding overhead.
The short bounds below certify this first test without adding a Lambda mass
definition or selecting a correction from measured masses. The independent
uds reference/boundary/binding execution remains open (PMHadrons TODO).
-/

/-- The spin-cancelled account retains the mean nucleon rest, not zero rest. -/
theorem lambda_template_rest :
    baryon (-3) 0 0 1 = HadronForm.template Composite.lambda0 +
      (HadronRest.restProton.value + HadronRest.restNeutron.value) / 2 := by
  rw [lambda_eq, HadronForm.lambda0_template, HadronRest.restProton_value,
    HadronRest.restNeutron_value]
  unfold nucleon strangeStep CompositeMasses.proton CompositeMasses.neutron
    CompositeMasses.base HadronRest.inverseD HadronRest.protonChargeLoad HadronRest.neutronSymmetry
  ring

/-- The inherited correction splits into reference, boundary and binding rows. -/
theorem lambda_rest_systems :
    baryon (-3) 0 0 1 - HadronForm.template Composite.lambda0 =
      NucleonLedger.reference +
      (NucleonLedger.boundary .proton + NucleonLedger.boundary .neutron) / 2 +
      (NucleonLedger.binding .proton + NucleonLedger.binding .neutron) / 2 := by
  rw [lambda_eq, HadronForm.lambda0_template]
  unfold nucleon strangeStep
  rw [← NucleonLedger.ledger_proton, ← NucleonLedger.ledger_neutron]
  simp only [NucleonLedger.ledger, NucleonLedger.hold_eq_sq, NucleonLedger.covering]
  ring

/-- Certified MeV bounds for the existing nucleon-referenced spin-step account. -/
theorem lambda_from_nucleon_mev :
    (1113.98188 : ℝ) < baryon (-3) 0 0 1 * CompositeMasses.me ∧
      baryon (-3) 0 0 1 * CompositeMasses.me < 1113.98190 := by
  rw [lambda_eq]
  unfold nucleon strangeStep CompositeMasses.me PMSubstrate.SIUnits.electronMassMeV
  rw [PMSubstrate.E8Values.sigma_eq]
  have hp := CompositeMasses.proton_value
  have hn := CompositeMasses.neutron_value
  have hg := CompositeMasses.g_b
  constructor <;> nlinarith [hp.1,hp.2,hn.1,hn.2,hg.1,hg.2]

/-- The inherited rest gives a positive shift but does not remove the open mechanism. -/
theorem lambda_inherited_rest_mev :
    (0.50309 : ℝ) <
      (baryon (-3) 0 0 1 - HadronForm.template Composite.lambda0) * CompositeMasses.me ∧
    (baryon (-3) 0 0 1 - HadronForm.template Composite.lambda0) * CompositeMasses.me < 0.50312 := by
  have h := lambda_from_nucleon_mev
  have ht := HadronForm.lambda0_template_mev
  constructor <;> nlinarith [h.1,h.2,ht.1,ht.2]

theorem sigma_eq : baryon 1 (-4) 0 1 = nucleon + strangeStep + 3 * line * (1 - strangeRatio) := by
  simp only [baryon, baryonSpin, baryon_unit]; push_cast; ring

theorem xi_eq : baryon 0 (-4) 1 2 =
    nucleon + 2 * strangeStep + 3 / 4 * line * (3 - 4 * strangeRatio + strangeRatio ^ 2) := by
  simp only [baryon, baryonSpin, baryon_unit]; push_cast; ring

theorem delta_eq : baryon 3 0 0 0 = nucleon + 9 / 2 * line := by
  simp only [baryon, baryonSpin, baryon_unit]; push_cast; ring

theorem sigmaStar_eq : baryon 1 2 0 1 =
    nucleon + strangeStep + 3 / 4 * line * (4 + 2 * strangeRatio) := by
  simp only [baryon, baryonSpin, baryon_unit]; push_cast; ring

theorem xiStar_eq : baryon 0 2 1 2 =
    nucleon + 2 * strangeStep + 3 / 4 * line * (3 + 2 * strangeRatio + strangeRatio ^ 2) := by
  simp only [baryon, baryonSpin, baryon_unit]; push_cast; ring

theorem omega_eq : baryon 0 0 3 3 =
    nucleon + 3 * strangeStep + 3 / 4 * line * (3 + 3 * strangeRatio ^ 2) := by
  simp only [baryon, baryonSpin, baryon_unit]; push_cast; ring

/-! ## Spin steps within one content -/

/-- One light flip in a baryon, isolated by `Σ_Q − Λ_Q`: `3` lines. -/
theorem sigmaQ_minus_lambdaQ : baryonSpin 1 0 0 - baryonSpin (-3) 0 0 = 3 * line := by
  simp only [baryonSpin, baryon_unit]; push_cast; ring

theorem delta_minus_nucleon : baryon 3 0 0 0 - baryon (-3) 0 0 0 = 9 / 2 * line := by
  simp only [baryon, baryonSpin, baryon_unit]; push_cast; ring

theorem sigma_minus_lambda :
    baryon 1 (-4) 0 1 - baryon (-3) 0 0 1 = 3 * line * (1 - strangeRatio) := by
  simp only [baryon, baryonSpin, baryon_unit]; push_cast; ring

theorem sigmaStar_minus_sigma :
    baryon 1 2 0 1 - baryon 1 (-4) 0 1 = 9 / 2 * line * strangeRatio := by
  simp only [baryon, baryonSpin, baryon_unit]; push_cast; ring

theorem xiStar_minus_xi :
    baryon 0 2 1 2 - baryon 0 (-4) 1 2 = 9 / 2 * line * strangeRatio := by
  simp only [baryon, baryonSpin, baryon_unit]; push_cast; ring

/-! ## The mesons -/

theorem rho_eq : meson 1 0 0 0 = pion + 9 * line := by
  simp only [meson, mesonSpin, meson_unit]; push_cast; ring

theorem kaon_eq : meson 0 (-3) 0 1 = pion + strangeStep + 27 / 4 * line * (1 - strangeRatio) := by
  simp only [meson, mesonSpin, meson_unit]; push_cast; ring

theorem kstar_eq : meson 0 1 0 1 = pion + strangeStep + 9 / 4 * line * (3 + strangeRatio) := by
  simp only [meson, mesonSpin, meson_unit]; push_cast; ring

theorem phi_eq : meson 0 0 1 2 = pion + 2 * strangeStep + 9 / 4 * line * (3 + strangeRatio ^ 2) := by
  simp only [meson, mesonSpin, meson_unit]; push_cast; ring

theorem kstar_minus_kaon : meson 0 1 0 1 - meson 0 (-3) 0 1 = 9 * line * strangeRatio := by
  simp only [meson, mesonSpin, meson_unit]; push_cast; ring

theorem rho_minus_pion : meson 1 0 0 0 - meson (-3) 0 0 0 = 9 * line := by
  simp only [meson, mesonSpin, meson_unit]; push_cast; ring

end PMHadrons.SpinFlip
