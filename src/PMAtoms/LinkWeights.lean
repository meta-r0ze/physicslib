import PMAtoms.Invariants
import HadronsSubstrate.NucleonLedger
import Mathlib.Tactic

/-!
# Link weights from the nucleon ledger

The nuclear link weights reuse the nucleon's covering (Encoding row, the binding
Protocol's saving) and its boundary term (Impedance row). See HadronsSubstrate OVERVIEW,
"The composite as three nested systems". The common weight reads the covering
with its sign reversed: `coveringWeight_eq_covering`. The splitting is the neutron's
boundary term: `boundaryWeight_eq_boundary`.

`pp = coveringWeight`, `pn = coveringWeight - boundaryWeight`,
`nn = coveringWeight + boundaryWeight`. The common weight is the covering: in the
nucleus it sits in N2 (the isospin record, Reversible Encoding), as the nucleon's
covering sits in its Encoding row (HadronsSubstrate `NucleonBase.base_residual_pair_covering`).
The old "Map" label is retired. These equalities identify existing terms. They do
not derive a new link price or change a value.
-/

noncomputable section
namespace PMAtoms
open HadronsSubstrate.CompositeMasses

/-- The covering weight `πD` (the nucleon's binding covering, Encoding row). -/
def coveringWeight : ℝ := Real.pi * (D : ℝ)

/-- The boundary term `σ/2`, the hetero/homo splitting. -/
def boundaryWeight : ℝ := (σ : ℝ) / 2

/-- The common weight is the nucleon's covering saving with the sign reversed. -/
theorem coveringWeight_eq_covering : coveringWeight = -HadronsSubstrate.NucleonLedger.covering := by
  simp [coveringWeight, HadronsSubstrate.NucleonLedger.covering]

/-- The splitting weight is the neutron's boundary term. -/
theorem boundaryWeight_eq_boundary :
    boundaryWeight = HadronsSubstrate.NucleonLedger.boundary .neutron := rfl

def ppWeight : ℝ := coveringWeight
def pnWeight : ℝ := coveringWeight - boundaryWeight
def nnWeight : ℝ := coveringWeight + boundaryWeight

theorem ppWeight_eq : ppWeight = Real.pi * 4 := by
  simp [ppWeight, coveringWeight, D]

theorem pnWeight_eq : pnWeight = Real.pi * 4 - 5 / 2 := by
  simp [pnWeight, coveringWeight, boundaryWeight, D, σ]

theorem nnWeight_eq : nnWeight = Real.pi * 4 + 5 / 2 := by
  simp [nnWeight, coveringWeight, boundaryWeight, D, σ]

/-- The proton base is exactly `Δ² − coveringWeight − 1/D`. -/
theorem base_eq : base = (Δ : ℝ) ^ 2 - coveringWeight - 1 / (D : ℝ) := by
  unfold base coveringWeight
  rw [show (E8Substrate.E8Values.Delta : ℝ) = (Δ : ℝ) from rfl,
    show (E8Substrate.E8Values.D : ℝ) = (D : ℝ) from rfl]

/-- The neutron mass adds the boundary weight `σ/2` on top of its base. -/
theorem neutron_boundary :
    neutron = base + boundaryWeight + 3 * E8Substrate.tollTerm E8Substrate.baseline -
      E8Substrate.marginTerm E8Substrate.baseline := by
  unfold neutron boundaryWeight
  rw [show (E8Substrate.E8Values.sigma : ℝ) = (σ : ℝ) from rfl,
    show (E8Substrate.E8Values.chi : ℝ) = (χ : ℝ) from rfl]
  norm_num [σ, χ, E8Substrate.baseline]

/-- The hetero link is the map weight minus the boundary weight. -/
theorem pnWeight_map : pnWeight = ppWeight - boundaryWeight := rfl

/-- The homo link is the map weight plus the boundary weight. -/
theorem nnWeight_map : nnWeight = ppWeight + boundaryWeight := rfl

end PMAtoms
