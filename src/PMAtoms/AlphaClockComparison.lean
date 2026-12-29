import AtomSubstrate.Nucleus
import PMAtoms.AlphaFinite
import PMAtoms.ClockHierarchy
import Mathlib.Tactic

/-! **Experimental/candidate module.** Not part of `certifiedMass`.

# Capacity clocks vs nested clocks

The current alpha attempt uses

`attempt = workload / Δ`,

i.e. a capacity convention: more parallel channels give a shorter effective
period `Δ / workload`.

A nested gated-clock convention would instead use

`period = workload · Δ`.

This module proves the two conventions and their ratio. The capacity convention is
PersistenceMechanics' parallel-channel rule: `⌊min(Z,N)/2⌋` alpha channels, each attempting
once per period, add their rates (`alphaAttempt_parallel`, `Rates.parallelRate`). The nested
convention is serial gating (`ClockHierarchy`): it would need each channel to wait on the others.
Open: derive that the alpha channels share no gate (they are independent).
-/

noncomputable section
namespace PMAtoms.AlphaClockComparison
open AtomSubstrate
open PMAtoms ParticleAction E8Constants

/-- Capacity-convention period. -/
def capacityPeriod (workload : ℝ) : ℝ := periodUpdates / workload

/-- Nested/gated-convention period. -/
def gatedPeriod (workload : ℝ) : ℝ := workload * periodUpdates

theorem alphaFlux_eq_inv_period : alphaFlux = 1 / periodUpdates := by
  rw [alphaFlux_eq, periodUpdates_eq]

/-- The current alpha attempt is the inverse capacity period. -/
theorem alphaAttempt_eq_inv_capacityPeriod {p : Nuclide}
    (hZ : 2 ≤ p.Z) (hN : 2 ≤ p.N) :
    alphaAttempt p = 1 / capacityPeriod (alphaWorkload p) := by
  have hw : 0 < alphaWorkload p := alphaWorkload_pos hZ hN
  unfold alphaAttempt capacityPeriod
  rw [alphaFlux_eq_inv_period]
  field_simp [hw.ne']

/-- A nested attempt is the inverse gated period. -/
def alphaNestedAttempt (p : Nuclide) : ℝ :=
  1 / gatedPeriod (alphaWorkload p)

theorem alphaNestedAttempt_eq {p : Nuclide} :
    alphaNestedAttempt p = 1 / (alphaWorkload p * periodUpdates) := rfl

/-- Capacity and nested conventions differ by the square of the workload. -/
theorem capacity_vs_nested_ratio {workload : ℝ} (hw : 0 < workload) :
    (1 / capacityPeriod workload) / (1 / gatedPeriod workload) = workload ^ 2 := by
  have ht : (0 : ℝ) < periodUpdates := by rw [periodUpdates_eq]; norm_num
  unfold capacityPeriod gatedPeriod
  field_simp [hw.ne', ht.ne']

theorem alpha_capacity_vs_nested_ratio {p : Nuclide}
    (hZ : 2 ≤ p.Z) (hN : 2 ≤ p.N) :
    alphaAttempt p / alphaNestedAttempt p = (alphaWorkload p) ^ 2 := by
  rw [alphaAttempt_eq_inv_capacityPeriod hZ hN]
  unfold alphaNestedAttempt
  exact capacity_vs_nested_ratio (alphaWorkload_pos hZ hN)

/-- **The capacity convention is parallel channels**: the alpha attempt is the parallel rate of
`⌊min(Z,N)/2⌋` channels, each with the per-period flux. -/
theorem alphaAttempt_parallel (p : Nuclide) :
    alphaAttempt p =
      PersistenceMechanics.Rates.parallelRate (List.replicate (min p.Z p.N / 2) alphaFlux) := by
  unfold alphaAttempt alphaWorkload alphaCapacity PersistenceMechanics.Rates.parallelRate
  rw [List.sum_replicate, nsmul_eq_mul]

/-- Concrete check of the example hierarchy `10 · 2 · 6 · 43`. -/
theorem nestedPeriod_10_2_6 : nestedPeriod [10, 2, 6] = 5160 := by
  norm_num [nestedPeriod, periodUpdates_eq]

end PMAtoms.AlphaClockComparison
