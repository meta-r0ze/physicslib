import PMAtoms.Invariants
import HadronConstants.NucleonBase
import Mathlib.Tactic

/-!
# Link weights from the nucleon ledger

The nuclear link weights reuse the nucleon's covering (Interface row, the binding
Protocol's saving) and its boundary term (Impedance row). See HadronConstants `CompositeTemplate`. The common weight reads the covering
with its sign reversed: `coveringWeight_eq_covering`. The splitting is the neutron's
boundary term: `boundaryWeight_eq_boundary`.

`pp = coveringWeight`, `pn = coveringWeight - boundaryWeight`,
`nn = coveringWeight + boundaryWeight`. The common weight is the covering: in the
nucleus it sits in N2 (the isospin record, Reversible Encoding), as the nucleon's
covering sits in its Interface row (HadronAction `HadronForm.base_residual_pair_covering`).
The old "Map" label is retired. These equalities identify existing terms. They do
not derive a new link price or change a value.
-/

noncomputable section
namespace PMAtoms
open HadronConstants.CompositeMasses HadronConstants.CompositeTemplate HadronAction.HadronForm

/-- The covering weight `πD` (the nucleon's binding covering, Interface row). -/
def coveringWeight : ℝ := Real.pi * (D : ℝ)

/-- The boundary term `σ/2`, the hetero/homo splitting. -/
def boundaryWeight : ℝ := (σ : ℝ) / 2

/-- The common weight is the nucleon's covering saving with the sign reversed. -/
theorem coveringWeight_eq_covering : coveringWeight = -covering HadronSubstrate.Composite.proton := by
  simp only [coveringWeight, D, covering, proton_closes, ↓reduceIte, neg_neg]

/-- The splitting weight is the neutron's boundary term. -/
theorem boundaryWeight_eq_boundary :
    boundaryWeight = boundary HadronSubstrate.Composite.neutron
      (proposed HadronSubstrate.Composite.neutron) := by
  simp only [boundaryWeight, σ, boundary, proposed, neutron_closes, charged_switches.2.1,
    lineParts_neutron, Nat.not_lt_zero, ↓reduceIte]
  ring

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
theorem base_eq :
    template HadronSubstrate.Composite.proton + reference HadronSubstrate.Composite.proton =
      (Δ : ℝ) ^ 2 - coveringWeight - 1 / (D : ℝ) := by
  rw [HadronConstants.NucleonBase.base_eq_causalCone proton_closes lineParts_proton,
    HadronSubstrate.CausalCone.causalCone_eq_sq, Nat.cast_pow, coveringWeight_eq_covering]
  unfold HadronSubstrate.Units.inverseD D Δ
  ring

/-- The neutron adds the boundary weight and the row's binding. -/
theorem neutron_boundary :
    neutron = template HadronSubstrate.Composite.neutron + reference HadronSubstrate.Composite.neutron +
      boundaryWeight + binding (proposed HadronSubstrate.Composite.neutron) := by
  rw [neutron, closed_row neutron_closes, boundaryWeight_eq_boundary]
  unfold rest
  ring

/-- The hetero link is the map weight minus the boundary weight. -/
theorem pnWeight_map : pnWeight = ppWeight - boundaryWeight := rfl

/-- The homo link is the map weight plus the boundary weight. -/
theorem nnWeight_map : nnWeight = ppWeight + boundaryWeight := rfl

end PMAtoms
