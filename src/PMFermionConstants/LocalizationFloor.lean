import PMFermionConstants.LocalizationEconomy
import PMElementaryParticles.GenerationIndexBridge
import PMConstants.JointConstants
import PMFermionConstants.LinkBudget
/-!
# The link budget against the held cones

`GenerationSharesCone`: a generation's record lies in its tier's cone. `pm_budget_ratio`,
`budget_between_volume_and_four`: the link budget lies between `Delta^3` and `Delta^4`, so a
record can hold a volume but not a full four-dimensional standing wave (PM-5 capacity ceiling).
-/
noncomputable section
namespace PMFermionConstants.Localization
open PMElementaryParticles
open Finset PersistenceMechanics PMSubstrate PMSubstrate.E8Values
open PMSubstrate.ImpedanceTerms PersistencePremises.CausalCones SectorCurrency

/-- [Named generation-to-cone FLOOR] Requires the open occupied-sector and
family ordering map. A reference/key bijection alone does not supply it. -/
def GenerationSharesCone {R : Type*} (generation : R → PMSubstrate.Generation)
 (generationTier : PMSubstrate.Generation → Tier) (mass : R → ℝ) (regulationProvision : R → Tier → ℝ) : Prop :=
 ∀ r,regulationProvision r (generationTier (generation r))≤mass r

theorem pm_budget_ratio :
 46<LinkBudget.linkBudget/((D:ℝ)*Delta^2) ∧
 LinkBudget.linkBudget/((D:ℝ)*Delta^2)<47 := by
 rw [show LinkBudget.linkBudget=PMConstants.ElectroweakE8.vevRatio causalCoupling/Real.sqrt 2 from rfl]
 have hv := PMConstants.JointConstants.vev_ratio_bounds
 have hs := PMConstants.JointConstants.sqrt_two_bounds
 have hc : (D:ℝ)*Delta^2=(7396:ℝ) := by norm_num [D_eq,Delta_eq]
 rw [hc]
 have hd : 0<Real.sqrt 2*7396 := by positivity
 constructor
 · rw [div_div]
   apply (lt_div_iff₀ hd).2
   nlinarith [hv.1,hs.2]
 · rw [div_div]
   apply (div_lt_iff₀ hd).2
   nlinarith [hv.2,hs.1]

/-- **The budget lies between the volume and the four-volume of one refresh.**
A record that would hold a full four-dimensional standing wave (Delta^4 events) cannot
fit the link budget; a volume (Delta^3) fits. PM-5 (Protocol Resonance Tiers) states this
capacity ceiling; here it follows from the PM budget bounds. -/
theorem budget_between_volume_and_four :
 (Delta:ℝ)^3<LinkBudget.linkBudget ∧ LinkBudget.linkBudget<(Delta:ℝ)^4 := by
 have h := pm_budget_ratio
 have hc : (0:ℝ)<(D:ℝ)*Delta^2 := by norm_num [D_eq,Delta_eq]
 have h1 := (lt_div_iff₀ hc).1 h.1
 have h2 := (div_lt_iff₀ hc).1 h.2
 have hd : (D:ℝ)*Delta^2=7396 := by norm_num [D_eq,Delta_eq]
 rw [hd] at h1 h2
 have h3 : (Delta:ℝ)^3=79507 := by norm_num [Delta_eq]
 have h4 : (Delta:ℝ)^4=3418801 := by norm_num [Delta_eq]
 rw [h3,h4]
 constructor <;> linarith

end PMFermionConstants.Localization
