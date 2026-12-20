import HadronConstants.CompositeMasses
import E8Substrate.OccupancyCost

/-! # The nucleon row in the integer footprint currency used by PMAtoms. -/

noncomputable section
namespace HadronConstants.NucleonBase
open HadronSubstrate HadronAction.HadronForm CompositeTemplate E8Substrate.OccupancyCost

theorem base_eq_causalCone {x : Composite} (hc : Closes x) (hl : lineParts x = 0) :
    template x + reference x = (CausalCone.causalCone : ℝ) + covering x + Units.inverseD := by
  simp only [template, hold, reference, hc, ↓reduceIte, lineCost_of_zero hl, add_zero]

/-- The footprint stores whole Margin units as integers. Only a fractional
share stays in the residual. Both representations read the row coefficients. -/
def footprint (n : Nucleon) : Footprint :=
  let x := n.toComposite
  let p := proposed x
  { events := CausalCone.causalCone
    toll := p.tollLegs
    margin := if p.marginDivisor = 1 then -1 else 0
    residual := covering x + reference x + boundary x p +
      (if p.marginDivisor = 1 then 0 else margin p) + p.bindingCoupling }

theorem row_eq_cost (n : Nucleon) : row n.toComposite = cost (footprint n) := by
  have hc : Closes n.toComposite := by cases n; exact proton_closes; exact neutron_closes
  have hl : lineParts n.toComposite = 0 := by cases n; exact lineParts_proton; exact lineParts_neutron
  rw [closed_row hc]
  simp only [cost, footprint, template, hold, hc, ↓reduceIte, lineCost_of_zero hl,
    rest, binding, margin, Nat.cast_zero, Int.cast_zero]
  split <;> simp_all only [Int.cast_neg, Int.cast_one, Int.cast_zero, div_one] <;> ring

theorem proton_eq_cost : CompositeMasses.proton = cost (footprint .proton) := row_eq_cost .proton
theorem neutron_eq_cost : CompositeMasses.neutron = cost (footprint .neutron) := row_eq_cost .neutron

end HadronConstants.NucleonBase
