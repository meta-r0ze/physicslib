import HadronAction.HadronForm
import HadronConstants.HadronTemplate
import HadronConstants.NucleonLedger
import E8Action.PairSubRecord
import HadronConstants.MagneticShare
import HadronSubstrate.Units

/-!
# The light hadron spectrum from the pair spin price

E8Action `PairSubRecord`: a pair's spin pattern is priced per unit `σᵢ·σⱼ` at one line per colour
state over four (`unitPrice`): `3/4` line in a baryon (two quarks, 3 colour states), `9/4` line in
a meson (quark and antiquark, 9), each part scaled by its light-to-own mass ratio. A spin-0 pair
(`−3` units) is credited, an aligned pair (`+1`) pays. One line is `πΔ` electron masses (`Units.line`);
`r = m_l/m_s` (`strangeRatio`), with the light part `(m_p + m_n)/6` and the strange part
`MagneticShare.strangeShare`, which is the light part plus the closed line-part cost
`(σ/2)α⁻¹` (`HadronConstants.strangeStep`).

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
open HadronSubstrate HadronAction
namespace HadronConstants.SpinFlip
open E8Action.PairSubRecord
open HadronConstants.NucleonLedger
open HadronForm CompositeTemplate
open HadronSubstrate.Units

/-- The light part, `(m_p + m_n)/6`. -/
def lightPart : ℝ := (CompositeMasses.proton + CompositeMasses.neutron) / 6

/-- `r = m_l/m_s`. -/
def strangeRatio : ℝ := lightPart / MagneticShare.strangeShare

theorem strangeShare_eq : MagneticShare.strangeShare = lightPart + strangeStep := rfl

theorem baryon_unit : unitPrice quarkPairStates line 1 1 = 3 / 4 * line := by
  unfold unitPrice; rw [quarkPairStates_eq]; push_cast; ring

theorem meson_unit : unitPrice quarkAntiquarkPairStates line 1 1 = 9 / 4 * line := by
  unfold unitPrice; rw [quarkAntiquarkPairStates_eq]; push_cast; ring

/-- The nucleon, isospin mean. -/
def nucleon : ℝ := (CompositeMasses.proton + CompositeMasses.neutron) / 2

/-- **A baryon from the nucleon**: `ns` strange parts and spin totals `(a, b, c)`. -/
def baryon (a b c : ℚ) (ns : ℕ) : ℝ :=
  withSpin (nucleon + ns * strangeStep) true ⟨strangeRatio, a, b, c⟩

/-- The pion, isospin mean. -/
def pion : ℝ := (2 * CompositeMasses.pionPlus + CompositeMasses.pion0) / 3

/-- **A meson from the pion.** -/
def meson (a b c : ℚ) (ns : ℕ) : ℝ :=
  withSpin (pion + ns * strangeStep) false ⟨strangeRatio, a, b, c⟩

/-! ## The baryons -/

theorem lambda_eq : baryon (-3) 0 0 1 = nucleon + strangeStep := by
  rw [baryon, spin_anchor]; simp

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
uds reference/boundary/binding execution remains open (HadronConstants TODO).
-/

/-- The spin-cancelled account retains the mean nucleon rest, not zero rest. -/
theorem lambda_template_rest :
    baryon (-3) 0 0 1 = CompositeTemplate.template Composite.lambda0 +
      (rest Composite.proton (proposed Composite.proton) + rest Composite.neutron (proposed Composite.neutron)) / 2 := by
  rw [lambda_eq, HadronTemplate.lambda0_template]
  unfold nucleon strangeStep
  rw [HadronTemplate.proton_template, HadronTemplate.neutron_template]
  simp only [template, hold, covering, proton_closes, neutron_closes, ↓reduceIte,
    lineCost_of_zero lineParts_proton, lineCost_of_zero lineParts_neutron,
    CausalCone.causalCone_eq_sq, Nat.cast_pow]
  ring

/-- The inherited correction splits into reference, boundary and binding rows. -/
theorem lambda_rest_systems :
    baryon (-3) 0 0 1 - CompositeTemplate.template Composite.lambda0 =
      reference Composite.proton +
      (boundary Composite.proton (proposed Composite.proton) + boundary Composite.neutron (proposed Composite.neutron)) / 2 +
      (binding (proposed Composite.proton) + binding (proposed Composite.neutron)) / 2 := by
  rw [lambda_template_rest]
  simp only [rest, reference, proton_closes, neutron_closes, ↓reduceIte]
  ring

/-- Certified MeV bounds for the existing nucleon-referenced spin-step account. -/
theorem lambda_from_nucleon_mev :
    (1113.98188 : ℝ) < baryon (-3) 0 0 1 * CompositeMasses.me ∧
      baryon (-3) 0 0 1 * CompositeMasses.me < 1113.98190 := by
  rw [lambda_eq]
  unfold nucleon strangeStep CompositeMasses.me E8Substrate.SIUnits.electronMassMeV
  rw [E8Substrate.E8Values.sigma_eq]
  have hp := CompositeMasses.proton_value
  have hn := CompositeMasses.neutron_value
  have hg := CompositeMasses.g_b
  constructor <;> nlinarith [hp.1,hp.2,hn.1,hn.2,hg.1,hg.2]

/-- The inherited rest gives a positive shift but does not remove the open mechanism. -/
theorem lambda_inherited_rest_mev :
    (0.50309 : ℝ) <
      (baryon (-3) 0 0 1 - CompositeTemplate.template Composite.lambda0) * CompositeMasses.me ∧
    (baryon (-3) 0 0 1 - CompositeTemplate.template Composite.lambda0) * CompositeMasses.me < 0.50312 := by
  have h := lambda_from_nucleon_mev
  have ht := HadronTemplate.lambda0_template_mev
  constructor <;> nlinarith [h.1,h.2,ht.1,ht.2]

theorem sigma_eq : baryon 1 (-4) 0 1 = nucleon + strangeStep + 3 * line * (1 - strangeRatio) := by
  simp only [baryon, withSpin, spin, ↓reduceIte, baryon_unit]; push_cast; ring

theorem xi_eq : baryon 0 (-4) 1 2 =
    nucleon + 2 * strangeStep + 3 / 4 * line * (3 - 4 * strangeRatio + strangeRatio ^ 2) := by
  simp only [baryon, withSpin, spin, ↓reduceIte, baryon_unit]; push_cast; ring

theorem delta_eq : baryon 3 0 0 0 = nucleon + 9 / 2 * line := by
  simp only [baryon, withSpin, spin, ↓reduceIte, baryon_unit]; push_cast; ring

theorem sigmaStar_eq : baryon 1 2 0 1 =
    nucleon + strangeStep + 3 / 4 * line * (4 + 2 * strangeRatio) := by
  simp only [baryon, withSpin, spin, ↓reduceIte, baryon_unit]; push_cast; ring

theorem xiStar_eq : baryon 0 2 1 2 =
    nucleon + 2 * strangeStep + 3 / 4 * line * (3 + 2 * strangeRatio + strangeRatio ^ 2) := by
  simp only [baryon, withSpin, spin, ↓reduceIte, baryon_unit]; push_cast; ring

theorem omega_eq : baryon 0 0 3 3 =
    nucleon + 3 * strangeStep + 3 / 4 * line * (3 + 3 * strangeRatio ^ 2) := by
  simp only [baryon, withSpin, spin, ↓reduceIte, baryon_unit]; push_cast; ring

/-! ## Spin steps within one content -/

/-- One light flip in a baryon, isolated by `Σ_Q − Λ_Q`: `3` lines. -/
theorem sigmaQ_minus_lambdaQ : baryon 1 0 0 0 - baryon (-3) 0 0 0 = 3 * line := by
  simp only [baryon, withSpin, spin, ↓reduceIte, baryon_unit]; push_cast; ring

theorem delta_minus_nucleon : baryon 3 0 0 0 - baryon (-3) 0 0 0 = 9 / 2 * line := by
  simp only [baryon, withSpin, spin, ↓reduceIte, baryon_unit]; push_cast; ring

theorem sigma_minus_lambda :
    baryon 1 (-4) 0 1 - baryon (-3) 0 0 1 = 3 * line * (1 - strangeRatio) := by
  simp only [baryon, withSpin, spin, ↓reduceIte, baryon_unit]; push_cast; ring

theorem sigmaStar_minus_sigma :
    baryon 1 2 0 1 - baryon 1 (-4) 0 1 = 9 / 2 * line * strangeRatio := by
  simp only [baryon, withSpin, spin, ↓reduceIte, baryon_unit]; push_cast; ring

theorem xiStar_minus_xi :
    baryon 0 2 1 2 - baryon 0 (-4) 1 2 = 9 / 2 * line * strangeRatio := by
  simp only [baryon, withSpin, spin, ↓reduceIte, baryon_unit]; push_cast; ring

/-! ## The mesons -/

theorem rho_eq : meson 1 0 0 0 = pion + 9 * line := by
  simp only [meson, withSpin, spin, Bool.false_eq_true, ↓reduceIte, meson_unit]; push_cast; ring

theorem kaon_eq : meson 0 (-3) 0 1 = pion + strangeStep + 27 / 4 * line * (1 - strangeRatio) := by
  simp only [meson, withSpin, spin, Bool.false_eq_true, ↓reduceIte, meson_unit]; push_cast; ring

theorem kstar_eq : meson 0 1 0 1 = pion + strangeStep + 9 / 4 * line * (3 + strangeRatio) := by
  simp only [meson, withSpin, spin, Bool.false_eq_true, ↓reduceIte, meson_unit]; push_cast; ring

theorem phi_eq : meson 0 0 1 2 = pion + 2 * strangeStep + 9 / 4 * line * (3 + strangeRatio ^ 2) := by
  simp only [meson, withSpin, spin, Bool.false_eq_true, ↓reduceIte, meson_unit]; push_cast; ring

theorem kstar_minus_kaon : meson 0 1 0 1 - meson 0 (-3) 0 1 = 9 * line * strangeRatio := by
  simp only [meson, withSpin, spin, Bool.false_eq_true, ↓reduceIte, meson_unit]; push_cast; ring

theorem rho_minus_pion : meson 1 0 0 0 - meson (-3) 0 0 0 = 9 * line := by
  simp only [meson, withSpin, spin, Bool.false_eq_true, ↓reduceIte, meson_unit]; push_cast; ring

/-- The Δ projector occupation difference is exactly the row increment.
Adding both would book the same flip twice. -/
theorem delta_row_spin (n : Nucleon) (r : ℝ) :
    row n.toComposite (sector := some ⟨r, 3, 0, 0⟩) = deltaLedger n := by
  rw [deltaLedger_eq]
  have hc : Closes n.toComposite := by
    cases n
    · exact proton_closes
    · exact neutron_closes
  simp only [row, hc, decide_true, withSpin, spin, ↓reduceIte, baryon_unit]
  unfold line
  push_cast
  ring

/-- A singlet has zero gross exchange phase. The signed price
subtracts a common three-unit baseline per pair, including the
singlet. A saving against actual work needs a funded baseline. -/
theorem signed_baseline (units price : ℝ) :
    (units + 3) / 4 * (4 * price) - units * price = 3 * price := by ring

/-- Λ and Σ both replace two light-light pairs by two light-strange
pairs. Moving the zero to the singlet shifts both comparisons to N
by the same amount unless the non-spin baseline compensates. -/
theorem strange_baseline_shift (a b : ℚ) :
    let u := unitPrice quarkPairStates line 1 1
    ((a : ℝ) + 3) * u + ((b : ℝ) + 6) * (u * strangeRatio) - 6 * u =
      spin quarkPairStates strangeRatio a b 0 + 6 * u * (strangeRatio - 1) := by
  dsimp only
  unfold spin
  push_cast
  ring

/-- If the mixed pair responds differently in the two environments,
the splitting difference measures precisely that change under the
same additive weights. A spin-independent baseline cancels. -/
theorem environment_gap (ll lsSigma lsXi ss : ℝ) :
    ((ll + 2 * lsSigma) - (ll - 4 * lsSigma)) - ((2 * lsXi + ss) - (-4 * lsXi + ss)) =
      6 * (lsSigma - lsXi) := by ring

end HadronConstants.SpinFlip
