import PMFermionConstants.MassInterfaceTransmission
import PMKAutomaton.GradedWalls
import PMKAutomaton.WallBridge
import PMConstants.SectorLinks
import Mathlib.Analysis.SpecificLimits.Normed
/-!
# Subsystem C: the per-leg bounce series

`per_leg_series`, `L_leg_series`: the reflected-load series of one leg is `a / (1 - a)`, of `L` legs
`L a / (1 - a)`. `SubstrateLegIdentification`: `a = causalCoupling` (PM-2, a cited reading).
-/
noncomputable section
namespace PMFermionConstants.MassInterface
open PMElementaryParticles
open PersistenceMechanics ImpedanceMatching

theorem per_leg_series (a : ℝ) (ha : 0≤a) (ha1 : a<1) :
 (∑' n : ℕ,a^(n+1))=a/(1-a) := by
 have hh := (hasSum_geometric_of_abs_lt_one (r := a) (by rw [abs_of_nonneg ha]; exact ha1)).mul_left a
 simpa [pow_succ,mul_comm,div_eq_mul_inv] using hh.tsum_eq

theorem L_leg_series (L : ℕ) (a : ℝ) (ha : 0≤a) (ha1 : a<1) :
 (∑ _ : Fin L,∑' n : ℕ,a^(n+1))=(L:ℝ)*a/(1-a) := by
 rw [per_leg_series a ha ha1]
 simp [mul_div_assoc]

/-- Optional per-leg geometric-price identification. This does not identify a
return amplitude, squared reflection or physical leg count with that price. -/
def SubstrateLegIdentification (a : ℝ) : Prop := a=PMSubstrate.causalCoupling

end PMFermionConstants.MassInterface
