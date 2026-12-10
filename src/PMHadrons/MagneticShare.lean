import PMHadrons.AxialCount
import PMHadrons.CompositeMasses
import PersistenceMechanics.CapacityPartitioning

/-!
# Magnetic moments: each part read at its share of the whole

An external probe (a magnetic field) reaches a composite through its interface (Impedance
Matching, PMHadrons OVERVIEW "The composite as three nested systems"). The parts have no mass
reading of their own (colour rows are read only as ratios, FC `ReadoutScale`), so the probe reads
each part at its share of the whole's mass. Capacity Partitioning with no part distinguished
gives each of the three parts `M/3` (`part_share`, from `PersistenceMechanics.CapacityPartitioning.symmetric_share`).

* `magSigma`: the one-carrier magnetic operator `Q σ_z` (charge `2/3` for `u`, `−1/3` for `d`;
  carrier states as in `AxialCount`: `st = 2·spin + label`).
* `magnetic_counts`: on the 64 three-carrier states, `⟨p|Σ Q σ_z|p⟩ = 72` and
  `⟨n|Σ Q σ_z|n⟩ = −48` (both norms `72`), so the spin–flavour counts are `1` and `−2/3`
  (`magnetic_ratio`).
* `coreMoment`: the count times `m_p/(M/3)` nuclear magnetons. The proton's is `3`
  (`coreMoment_proton`), the neutron's `−2 m_p/m_n` (`coreMoment_neutron`).

Named premise (Impedance row for an external probe): each part is read at the whole's share.
Comparison (tools/carrier_magnetic_moment.py, not in Lean): with the carrier's pion cloud the
moments are `2.716` and `−1.877` against the measured `2.793` and `−1.913`; the native carrier
current alone (each part at its own mode energy, the bag reading) gives `1.83` and `−1.29`.
-/

noncomputable section
namespace PMHadrons.MagneticShare
open PMHadrons.AxialCount

/-- The one-carrier magnetic operator `Q σ_z`, diagonal in the carrier state. -/
def magSigma (o i : ℕ) : ℚ :=
  if o = i then (if i % 2 = 0 then 2 / 3 else -1 / 3) * (if i / 2 = 0 then 1 else -1) else 0

/-- **The spin–flavour magnetic counts.** -/
theorem magnetic_counts :
    inner proton (total magSigma proton) = 72 ∧ inner neutron (total magSigma neutron) = -48 := by
  decide +kernel

/-- **`μ_n/μ_p = −2/3` at the spin–flavour level.** -/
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

/-- The core moment in nuclear magnetons: spin–flavour count times `m_p/(M/3)`. -/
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

end PMHadrons.MagneticShare
