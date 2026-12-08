import PMFermionConstants.SectorMap
import PersistenceMechanics.MinimumMargin
/-!
# The Margin price per refresh

`refreshCost`, `refresh_cost_eq`: the correction cost per refresh, `tau price W / R`.
`cheapest_record`: the optimal gain `W / R` is admissible and minimal (`MinimumMargin`);
`cost_decreases_radius`. `RefreshTickIdentification`, `VacuumMarginPriceIdentification`,
`vacuum_price_positive`: the refresh length and the vacuum Margin price.
-/
noncomputable section
namespace PMFermionConstants.SectorMargin
open PMElementaryParticles
open Finset PersistenceMechanics PMSubstrate

/-- Supplied model-clock duration per refresh; all prices use the same units. -/
def refreshCost (tau price W R : ℝ) : ℝ :=
 tau*MinimumMargin.correctionCost price (MinimumMargin.optimalGain W R)

theorem refresh_cost_eq (tau price W R : ℝ) : refreshCost tau price W R=tau*price*W/R := by
 unfold refreshCost MinimumMargin.correctionCost MinimumMargin.optimalGain OperationalClock.demand
 ring

theorem cheapest_record (W R price : ℝ) (hW : 0<W) (hWR : W≤R) (hp : 0<price) :
 MinimumMargin.Admissible W R (W/R) ∧ MinimumMargin.Minimizes W R price (W/R) :=
 ⟨MinimumMargin.optimum_admissible W R hW hWR,
 (MinimumMargin.minimum_iff W R price _ hW hWR hp).2 rfl⟩

theorem cost_decreases_radius {tau price W R S : ℝ} (ht : 0<tau) (hp : 0<price)
 (hW : 0<W) (hR : 0<R) (hRS : R<S) : refreshCost tau price W S<refreshCost tau price W R := by
 rw [refresh_cost_eq,refresh_cost_eq]
 exact div_lt_div_of_pos_left (mul_pos (mul_pos ht hp) hW) hR hRS

/-- Optional named clock identification; the model need not be a walk tick. -/
def RefreshTickIdentification (tau : ℝ) : Prop := tau=(E8Values.Delta:ℝ)

/-- Substrate Margin price for a record: PM-1 states Margin for a localized
defect, and a record is one. It is a price, not a disturbance or viable radius. The vacuum scalar by itself supplies no correction model. -/
def VacuumMarginPriceIdentification (price : ℝ) : Prop := price=marginTerm baseline

theorem vacuum_price_positive {price : ℝ} (hv : VacuumMarginPriceIdentification price) : 0<price := by
 change price=marginTerm baseline at hv
 rw [hv]
 norm_num [marginTerm,baseline,Parameters.embeddingLoad,Parameters.intrinsicLoad]

end PMFermionConstants.SectorMargin
