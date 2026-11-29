import PMAction.TwoStreamDispersion
import PMElementaryParticles.LeptonMasses
import PMSubstrate.SpeciesFootprints
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Cell prices and conditional line-capacity arithmetic

The aligned-root operator is not assembled. Use the centered two-stream
principal rest phase here. Its maximum is pi per tick. The phase budget is
additive over ticks; it is not the principal argument of the period update.
The cell identity only splits the existing six-term impedance expression.
It does not derive five extra physical costs from a free walk.

The declared species ledgers are comparison targets. The ceiling gives the
least number of lines whose summed maximal phase budgets cover a target.
It does not identify ledger electron units with native phase units.
It does not construct lines, a particle, or a bound state. Quark targets are
confined comparison entries. The target Delta squared is the nucleon base
expression, with no downstream hadron import. No measured data enter.
-/
noncomputable section
namespace PMElementaryParticles.LineCapacity
open PMSubstrate PMSubstrate.E8Values PMAction.TwoStreamDispersion

/-- The maximal centered two-stream rest phase accumulated in one period. -/
def lineBudget : ℝ := (Delta : ℝ) * restPhase Real.pi

theorem lineBudget_eq : lineBudget = Real.pi * (Delta : ℝ) := by
  rw [lineBudget, rest_phase_eq _ Real.pi_pos.le le_rfl]
  ring

theorem lineBudget_capacity : lineBudget = capacityTerm baseline := by
  simpa [lineBudget, Delta_eq] using principal_period_max.2

theorem cell_pillars : impedance baseline = lineBudget + mapTerm baseline +
    protocolTerm baseline + governorTerm baseline + tollTerm baseline + marginTerm baseline := by
  rw [lineBudget_capacity]
  rfl

theorem lineBudget_pos : 0 < lineBudget := by
  rw [lineBudget_eq, Delta_eq]
  positivity

/-- Arithmetic coverage, not a persistence certificate. -/
def lines (target : ℝ) : ℕ := ⌈target / lineBudget⌉₊

theorem lines_le_iff (target : ℝ) (n : ℕ) :
    lines target ≤ n ↔ target ≤ (n : ℝ) * lineBudget := by
  rw [lines, Nat.ceil_le, div_le_iff₀ lineBudget_pos]

theorem lines_minimal (target : ℝ) :
    target ≤ (lines target : ℝ) * lineBudget ∧
      ∀ n : ℕ, target ≤ (n : ℝ) * lineBudget → lines target ≤ n := by
  exact ⟨(lines_le_iff target _).1 le_rfl, fun n h => (lines_le_iff target n).2 h⟩

private theorem lines_of_bounds (target : ℝ) (n : ℕ) (hn : n ≠ 0)
    (hl : ((n-1 : ℕ) : ℝ) * lineBudget < target)
    (hu : target ≤ (n : ℝ) * lineBudget) : lines target = n := by
  apply (Nat.ceil_eq_iff hn).2
  exact ⟨(lt_div_iff₀ lineBudget_pos).2 hl, (div_le_iff₀ lineBudget_pos).2 hu⟩

private theorem budget_bounds : 135.0884841043 < lineBudget ∧ lineBudget < 135.0884841044 := by
  rw [lineBudget_eq, Delta_eq]
  constructor <;> nlinarith [Real.pi_gt_d20, Real.pi_lt_d20]

theorem electron_lines : lines 1 = 1 := by
  apply lines_of_bounds _ _ (by decide)
  · norm_num
  · norm_num; linarith [budget_bounds.1]

theorem muon_lines : lines SpeciesFootprints.Lepton.muon = 2 := by
  apply lines_of_bounds _ _ (by decide)
  · norm_num; linarith [budget_bounds.2, LeptonMasses.muon_value.1]
  · norm_num; linarith [budget_bounds.1, LeptonMasses.muon_value.2]

theorem tau_lines : lines SpeciesFootprints.Lepton.tau = 26 := by
  rw [LeptonMasses.tau_value]
  apply lines_of_bounds _ _ (by decide)
  · norm_num; linarith [budget_bounds.2]
  · norm_num; linarith [budget_bounds.1]

open SpeciesFootprints.Quark in
/-- Exact rational comparison targets. They are not isolated quark spectra. -/
theorem quark_targets :
    up = 688/171 ∧ down = 172/19 ∧ strange = 31304/171 ∧
      charm = 1272112/513 ∧ bottom = 6996616/855 ∧ top = 1351619/4 := by
  rw [up_ledger, down_ledger, strange_ledger, charm_ledger, bottom_ledger, top_ledger]
  norm_num [anchorPoint, symWeight, anchorLine, dragSym, anchorArea, colourDim,
    latencyTerm, latencyRatio, anchorVolume, capLeakTerm, capLeak, η, overhead_eq]

open SpeciesFootprints.Quark in
theorem quark_lines : lines up = 1 ∧ lines down = 1 ∧ lines strange = 2 ∧
    lines charm = 19 ∧ lines bottom = 61 ∧ lines top = 2502 := by
  rcases quark_targets with ⟨hu, hd, hs, hc, hb, ht⟩
  rw [hu, hd, hs, hc, hb, ht]
  have h := budget_bounds
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    apply lines_of_bounds _ _ (by decide) <;> norm_num <;> linarith [h.1, h.2]

theorem nucleon_base_lines : lines ((Delta : ℝ)^2) = 14 := by
  apply lines_of_bounds _ _ (by decide)
  · norm_num; linarith [budget_bounds.2]
  · norm_num; linarith [budget_bounds.1]

end PMElementaryParticles.LineCapacity
