import PMAtoms.Invariants
import PMHadrons.NucleonLedger
import Mathlib.Tactic

/-!
# Link weights from the nucleon ledger

The nuclear link weights reuse the nucleon's covering (Encoding row, the binding
Protocol's saving) and its boundary term (Impedance row). See PMHadrons OVERVIEW,
"The composite as three nested systems". The common weight reads the covering
with its sign reversed: `mapWeight_eq_covering`. The splitting is the neutron's
boundary term: `boundaryWeight_eq_boundary`.

The existing names remain: `pp = mapWeight`, `pn = mapWeight - boundaryWeight`,
`nn = mapWeight + boundaryWeight`. `mapWeight` is the covering weight; its Map
label is still open (PMHadrons TODO section 1, "One label"). These equalities
identify existing terms. They do not derive a new link price or change a value.
-/

noncomputable section
namespace PMAtoms
open PMHadrons.CompositeMasses

/-- The covering weight `πD`. The existing Map label remains open. -/
def mapWeight : ℝ := Real.pi * (D : ℝ)

/-- The boundary term `σ/2`, the hetero/homo splitting. -/
def boundaryWeight : ℝ := (σ : ℝ) / 2

/-- The common weight is the nucleon's covering saving with the sign reversed. -/
theorem mapWeight_eq_covering : mapWeight = -PMHadrons.NucleonLedger.covering := by
  simp [mapWeight, PMHadrons.NucleonLedger.covering]

/-- The splitting weight is the neutron's boundary term. -/
theorem boundaryWeight_eq_boundary :
    boundaryWeight = PMHadrons.NucleonLedger.boundary .neutron := rfl

def ppWeight : ℝ := mapWeight
def pnWeight : ℝ := mapWeight - boundaryWeight
def nnWeight : ℝ := mapWeight + boundaryWeight

theorem ppWeight_eq : ppWeight = Real.pi * 4 := by
  simp [ppWeight, mapWeight, D]

theorem pnWeight_eq : pnWeight = Real.pi * 4 - 5 / 2 := by
  simp [pnWeight, mapWeight, boundaryWeight, D, σ]

theorem nnWeight_eq : nnWeight = Real.pi * 4 + 5 / 2 := by
  simp [nnWeight, mapWeight, boundaryWeight, D, σ]

/-- The proton base is exactly `Δ² − mapWeight − 1/D`. -/
theorem base_eq : base = (Δ : ℝ) ^ 2 - mapWeight - 1 / (D : ℝ) := by
  unfold base mapWeight
  rw [show (PMSubstrate.E8Values.Delta : ℝ) = (Δ : ℝ) from rfl,
    show (PMSubstrate.E8Values.D : ℝ) = (D : ℝ) from rfl]

/-- The neutron mass adds the boundary weight `σ/2` on top of its base. -/
theorem neutron_boundary :
    neutron = base + boundaryWeight + 3 * PMSubstrate.tollTerm PMSubstrate.baseline -
      PMSubstrate.marginTerm PMSubstrate.baseline := by
  unfold neutron boundaryWeight
  rw [show (PMSubstrate.E8Values.sigma : ℝ) = (σ : ℝ) from rfl,
    show (PMSubstrate.E8Values.chi : ℝ) = (χ : ℝ) from rfl]
  norm_num [σ, χ, PMSubstrate.baseline]

/-- The hetero link is the map weight minus the boundary weight. -/
theorem pnWeight_map : pnWeight = ppWeight - boundaryWeight := rfl

/-- The homo link is the map weight plus the boundary weight. -/
theorem nnWeight_map : nnWeight = ppWeight + boundaryWeight := rfl

end PMAtoms
