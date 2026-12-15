import HadronSubstrate.AxialCount
import HadronSubstrate.Units
import HadronConstants.CompositeMasses
import PersistenceMechanics.CapacityPartitioning

/-!
# Magnetic moments: each part read at its share of the whole

An external probe (a magnetic field) reaches a composite through its interface (Impedance
Matching). The parts have no isolated mass reading (colour rows are read only as ratios, FC `ReadoutScale`). This alone
does not determine a probe response or its effective inertia. The proposed reading assigns
each part a share of the whole's mass. Capacity Partitioning with no part distinguished
gives each of the three parts `M/3` (`part_share`, from `PersistenceMechanics.CapacityPartitioning.symmetric_share`).

* `magSigma`: the one-carrier magnetic operator `Q σ_z` (charge `2/3` for `u`, `−1/3` for `d`;
  carrier states as in `AxialCount`: `st = 2·spin + label`).
* `magnetic_counts`: on the 64 three-carrier states, `⟨p|Σ Q σ_z|p⟩ = 72` and
  `⟨n|Σ Q σ_z|n⟩ = −48` (both norms `72`), so the spin–flavor counts are `1` and `−2/3`
  (`magnetic_ratio`).
* `coreMoment`: the count times `m_p/(M/3)` nuclear magnetons. The proton's is `3`
  (`coreMoment_proton`), the neutron's `−2 m_p/m_n` (`coreMoment_neutron`).

* `strangeShare`, `lambdaCore`: the Λ's strange share `(m_p + m_n)/6 + (σ/2)α⁻¹` and core
  moment `−(1/3)·m_p/strangeShare`; measured `−0.613`.
* `omegaCore`: the Ω⁻ (three strange carriers, spin 3/2) is `3 μ_Λ` (`omegaCore_eq_three_lambda`):
  `−1.92255 < μ_Ω < −1.92252` (`omegaCore_bounds`); measured `−2.02(5)`, `−4.8%`.

Named premise (Impedance row for an external probe): each part is read at the whole's share.
Comparison (tools/carrier_magnetic_moment.py, not in Lean): with the carrier's pion cloud the
moments are `2.716` and `−1.877` against the measured `2.793` and `−1.913`; the native carrier
current alone (each part at its own mode energy, the bag reading) gives `1.83` and `−1.29`.
-/

noncomputable section
open HadronSubstrate
namespace HadronConstants.MagneticShare
open HadronSubstrate.AxialCount

/-- The one-carrier magnetic operator `Q σ_z`, diagonal in the carrier state. -/
def magSigma (o i : ℕ) : ℚ :=
  if o = i then (if i % 2 = 0 then 2 / 3 else -1 / 3) * (if i / 2 = 0 then 1 else -1) else 0

/-- **The spin–flavor magnetic counts.** -/
theorem magnetic_counts :
    inner proton (total magSigma proton) = 72 ∧ inner neutron (total magSigma neutron) = -48 := by
  decide +kernel

/-- **`μ_n/μ_p = −2/3` at the spin–flavor level.** -/
theorem magnetic_ratio :
    inner neutron (total magSigma neutron) / inner proton (total magSigma proton) = -2 / 3 := by
  rw [magnetic_counts.1, magnetic_counts.2]; norm_num

/-- **Each part's share of the whole is `M/3`.** This applies
`PersistenceMechanics.CapacityPartitioning.symmetric_share`. -/
theorem part_share (f : Fin 3 → ℝ) (M : ℝ)
    (hsym : ∀ σ : Equiv.Perm (Fin 3), ∀ i, f (σ i) = f i) (htot : ∑ i, f i = M) (i : Fin 3) :
    f i = M / 3 := by
  have h := PersistenceMechanics.CapacityPartitioning.symmetric_share (by norm_num) f M hsym htot i
  simpa using h

/-- The core moment in nuclear magnetons: spin–flavor count times `m_p/(M/3)`. -/
def coreMoment (count : ℚ) (M : ℝ) : ℝ := (count : ℝ) * (CompositeMasses.proton / (M / 3))

theorem proton_pos : 0 < CompositeMasses.proton := by
  linarith [CompositeMasses.proton_value.1]

theorem neutron_pos : 0 < CompositeMasses.neutron := by
  linarith [CompositeMasses.neutron_value.1]

/-- **The proton's core moment is `3`.** -/
theorem coreMoment_proton : coreMoment 1 CompositeMasses.proton = 3 := by
  unfold coreMoment
  have hp : CompositeMasses.proton ≠ 0 := proton_pos.ne'
  rw [Rat.cast_one, one_mul, div_div_eq_mul_div, mul_div_right_comm, div_self hp, one_mul]

/-- **The neutron's core moment is `−2 m_p/m_n`.** -/
theorem coreMoment_neutron :
    coreMoment (-2 / 3) CompositeMasses.neutron =
      -2 * CompositeMasses.proton / CompositeMasses.neutron := by
  unfold coreMoment
  push_cast
  rw [div_div_eq_mul_div]
  ring

/-- The strange part's share of the Λ: a light part's share of the nucleon, `(m_p + m_n)/6`,
plus the closed line-part cost `(σ/2)α⁻¹` (`HadronForm.lineCost`). In `m_e`. -/
def strangeShare : ℝ :=
  (CompositeMasses.proton + CompositeMasses.neutron) / 6 +
    HadronSubstrate.Units.strangeStep

/-- The Λ's core moment in nuclear magnetons: the strange carrier, charge `−1/3`, read at its
share. -/
def lambdaCore : ℝ := -(1 / 3) * (CompositeMasses.proton / strangeShare)

theorem strangeShare_bounds : (955.0627 : ℝ) < strangeShare ∧ strangeShare < 955.0628 := by
  unfold strangeShare HadronSubstrate.Units.strangeStep
  rw [E8Substrate.E8Values.sigma_eq]
  have hp := CompositeMasses.proton_value
  have hn := CompositeMasses.neutron_value
  have hg := ParticleAction.SharedUnits.g_b
  push_cast
  constructor <;> linarith [hp.1, hp.2, hn.1, hn.2, hg.1, hg.2]

theorem lambdaCore_bounds : (-0.64085 : ℝ) < lambdaCore ∧ lambdaCore < -0.64084 := by
  unfold lambdaCore
  have hs := strangeShare_bounds
  have hp := CompositeMasses.proton_value
  have hpos : (0 : ℝ) < strangeShare := by linarith [hs.1]
  constructor
  · -- −0.64085 < −(1/3)(p/s)  ⇔  p/s < 1.92255
    have : CompositeMasses.proton / strangeShare < 1.92255 := by
      rw [div_lt_iff₀ hpos]
      nlinarith [hs.1, hp.2]
    linarith
  · -- −(1/3)(p/s) < −0.64084  ⇔  1.92252 < p/s
    have : (1.92252 : ℝ) < CompositeMasses.proton / strangeShare := by
      rw [lt_div_iff₀ hpos]
      nlinarith [hs.2, hp.1]
    linarith

/-- The Ω⁻'s core moment in nuclear magnetons: three strange carriers, all spin up
(`Σ Q σ_z = 3 · (−1/3) = −1`), each read at the strange share. -/
def omegaCore : ℝ := -(CompositeMasses.proton / strangeShare)

theorem omegaCore_bounds : (-1.92255 : ℝ) < omegaCore ∧ omegaCore < -1.92252 := by
  unfold omegaCore
  have hs := strangeShare_bounds
  have hp := CompositeMasses.proton_value
  have hpos : (0 : ℝ) < strangeShare := by linarith [hs.1]
  constructor
  · have : CompositeMasses.proton / strangeShare < 1.92255 := by
      rw [div_lt_iff₀ hpos]; nlinarith [hs.1, hp.2]
    linarith
  · have : (1.92252 : ℝ) < CompositeMasses.proton / strangeShare := by
      rw [lt_div_iff₀ hpos]; nlinarith [hs.2, hp.1]
    linarith

theorem omegaCore_eq_three_lambda : omegaCore = 3 * lambdaCore := by
  unfold omegaCore lambdaCore
  ring

end HadronConstants.MagneticShare
