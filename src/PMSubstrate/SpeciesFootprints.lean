import PersistenceMechanics.LedgerSigns
import PersistenceMechanics.Requirements
import PMSubstrate.OccupancyCost
import PMSubstrate.E8Values

/-!
# Legacy charged-lepton footprints (to retire)

The v1 lepton ledgers, kept only until their users move to `PMFermionConstants.Values`
(EP TODO, "Legacy mass ledgers"). The quark ledgers and the sign grammar are retired (git history).
-/

noncomputable section
namespace PMSubstrate.SpeciesFootprints
open PMSubstrate.E8Values PMSubstrate.OccupancyCost

namespace Lepton

/-! ## Tier ledgers -/

/-- Muon (Tier 1, line): sweep through the internal symmetry. -/
def muonSweep : ℝ := (Delta : ℝ) * (sigma : ℝ)
/-- Muon: topological anchor. -/
def muonAnchor : ℝ := (chi : ℝ)
/-- Muon: double-cover spin phase lag. -/
def muonSpinLag : ℝ := 2 * Real.pi
/-- Muon: vacuum feedback load `(χ+σ)·α/(1−α)`. -/
def muonFeedback : ℝ := ((chi + sigma : ℕ) : ℝ) * PMSubstrate.causalCoupling / (1 - PMSubstrate.causalCoupling)

/-- The declared line footprint holds `σΔ` clock events. -/
def muonFootprint : Footprint :=
  { events := sigma * Delta
    map := -1
    residual := -muonSpinLag + muonFeedback }

/-- [Premise] Muon mass in `m_e` units in the declared species ledger. -/
abbrev muon : ℝ := cost muonFootprint

/-- The muon is exactly the sum of its named tier costs. -/
theorem muon_ledger :
    muon = (Delta : ℝ) * (sigma : ℝ) - (chi : ℝ) - 2 * Real.pi +
      ((chi + sigma : ℕ) : ℝ) * PMSubstrate.causalCoupling / (1 - PMSubstrate.causalCoupling) := by
  norm_num [muon, muonFootprint, cost, muonSpinLag, muonFeedback,
    PMSubstrate.mapTerm, PMSubstrate.baseline, chi_eq]
  ring

/-- **The feedback load is the recursive loop's fixed point.** The total load of the
admittance ladder `x = (χ+σ)α + α·x` is `(χ+σ)α/(1−α)`. -/
theorem muonFeedback_fixpoint (hα : PMSubstrate.causalCoupling ≠ 1) :
    muonFeedback = ((chi + sigma : ℕ) : ℝ) * PMSubstrate.causalCoupling + PMSubstrate.causalCoupling * muonFeedback := by
  have h : 1 - PMSubstrate.causalCoupling ≠ 0 := sub_ne_zero.mpr (Ne.symm hα)
  unfold muonFeedback
  field_simp
  ring

/-- Tau (Tier 2, area): boundary cost over the causal area. -/
def tauBoundary : ℝ := (chi : ℝ) * (Delta : ℝ) ^ 2
/-- Tau: inherited linear core latency. -/
def tauCoreLatency : ℝ := (sigma : ℝ) * (Delta : ℝ)
/-- Tau: spacetime anchors. -/
def tauAnchors : ℝ := (D : ℝ) + (chi : ℝ)

/-- The area footprint holds `χΔ² − σΔ` clock events and deducts one Map charge. -/
def tauFootprint : Footprint :=
  { events := chi * Delta ^ 2 - sigma * Delta
    map := -1
    residual := -(D : ℝ) }

/-- [Premise] Tau mass in `m_e` units in the declared species ledger. -/
def tau : ℝ := cost tauFootprint

/-- The tau is exactly the sum of its named tier costs. -/
theorem tau_ledger :
    tau = (chi : ℝ) * (Delta : ℝ) ^ 2 - (sigma : ℝ) * (Delta : ℝ) -
      ((D : ℝ) + (chi : ℝ)) := by
  have count_cost (n : ℕ) :
      cost { events := n, map := -1, residual := -(D : ℝ) } =
        (n : ℝ) - (chi : ℝ) - (D : ℝ) := by
    have hm : PMSubstrate.mapTerm PMSubstrate.baseline = (chi : ℝ) := rfl
    simp [cost, hm, sub_eq_add_neg]
  have h : sigma * Delta ≤ chi * Delta ^ 2 := by
    rw [sigma_eq, Delta_eq, chi_eq]
    omega
  unfold tau tauFootprint
  rw [count_cost, Nat.cast_sub h, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
  ring

end Lepton

end PMSubstrate.SpeciesFootprints
