import PMAction.PairSubRecord
import PMHadrons.MagneticShare

/-!
# Hadron spin steps from the pair flip

PMAction `PairSubRecord`: one flip of a pair from spin 0 to spin 1 costs one line per colour state
the pair holds its orientation on, `3` in a baryon (two quarks) and `9` in a meson (quark and
antiquark), scaled by each part's light-to-own mass ratio. One line is `πΔ` electron masses
(`line`); the strange ratio is `r = m_l/m_s` with the light part `(m_p + m_n)/6` and the strange
part `MagneticShare.strangeShare` (`strangeRatio`).

A baryon's aligned pairs by type (`PairSpin` per pair, light–light, light–strange,
strange–strange; spin–flavour weights): N `(3/2, 0, 0)`, Δ `(3, 0, 0)`, Λ `(0, 3/2, 0)`,
Σ `(1, 1/2, 0)`, Σ* `(1, 2, 0)`, Ξ `(0, 1/2, 1)`, Ξ* `(0, 2, 1)` (`baryonSpinCost`).

| Step | Closed form (lines) | `tools/pair_spin_flip.py`, MeV | Data, MeV |
| --- | --- | --- | --- |
| `Σ_Q − Λ_Q` (spin-averaged) | `3` (`sigmaQ_minus_lambdaQ`) | `207.1` | `210.5` (c), `206.5` (b) |
| Δ − N | `9/2` (`delta_minus_nucleon`) | `310.6` | `293.1` (Breit–Wigner) |
| Σ − Λ | `3(1 − r)` (`sigma_minus_lambda`) | `74.3` | `77.5` |
| Σ* − Σ, Ξ* − Ξ | `(9/2) r` (`sigmaStar_minus_sigma`, `xiStar_minus_xi`) | `199.2` | `191.4`, `215.1` |
| K* − K | `9 r` (`kstar_minus_kaon`) | `398.4` | `398.0` |
| ρ − π | `9` (`rho_minus_pion_lines`) | `621.3` | `637.2` |

The Δ is a transition (it fails Margin against N π, PMHadronsDecay TODO), so its Breit–Wigner and
pole masses differ by `22` MeV; its pion cloud (`tools/carrier_pion_cloud.py`, `0–90` MeV) is not
in this row.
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

/-- **A baryon's spin cost**: aligned pairs by type (light–light `a`, light–strange `b`,
strange–strange `c`), one baryon flip each, scaled by `r` per strange part. -/
def baryonSpinCost (a b c : ℚ) : ℝ :=
  flipPrice quarkPairStates line 1 1 * ((a : ℝ) + (b : ℝ) * strangeRatio + (c : ℝ) * strangeRatio ^ 2)

theorem baryon_flip_line : flipPrice quarkPairStates line 1 1 = 3 * line := baryon_flip line

/-- One light flip in a baryon, isolated by `Σ_Q − Λ_Q`: `3` lines. -/
theorem sigmaQ_minus_lambdaQ : baryonSpinCost 1 0 0 - baryonSpinCost 0 0 0 = 3 * line := by
  simp [baryonSpinCost, baryon_flip_line]

theorem delta_minus_nucleon : baryonSpinCost 3 0 0 - baryonSpinCost (3 / 2) 0 0 = 9 / 2 * line := by
  simp only [baryonSpinCost, baryon_flip_line]; push_cast; ring

theorem sigma_minus_lambda :
    baryonSpinCost 1 (1 / 2) 0 - baryonSpinCost 0 (3 / 2) 0 = 3 * line * (1 - strangeRatio) := by
  simp only [baryonSpinCost, baryon_flip_line]; push_cast; ring

theorem sigmaStar_minus_sigma :
    baryonSpinCost 1 2 0 - baryonSpinCost 1 (1 / 2) 0 = 9 / 2 * line * strangeRatio := by
  simp only [baryonSpinCost, baryon_flip_line]; push_cast; ring

theorem xiStar_minus_xi :
    baryonSpinCost 0 2 1 - baryonSpinCost 0 (1 / 2) 1 = 9 / 2 * line * strangeRatio := by
  simp only [baryonSpinCost, baryon_flip_line]; push_cast; ring

/-- K* − K: one meson flip of a light–strange pair, `9r` lines. -/
theorem kstar_minus_kaon :
    flipPrice quarkAntiquarkPairStates line 1 strangeRatio = 9 * line * strangeRatio := by
  simp [flipPrice, quarkAntiquarkPairStates_eq]

/-- ρ − π: one light meson flip, `9` lines. -/
theorem rho_minus_pion_lines : flipPrice quarkAntiquarkPairStates line 1 1 = 9 * line :=
  meson_flip line

end PMHadrons.SpinFlip
