import E8Substrate.OccupancyCost
import HadronConstants.CompositeMasses
import HadronSubstrate.CausalCone
import E8Substrate.PersistenceCounts
import Mathlib.Tactic
import HadronConstants.MesonMasses
import ParticleConstants.LightPair

/-!

# The proposed nucleon base on the causal cone

The proposed nucleon base `Δ² − πD − 1/D` reads its leading term as the one-cycle causal cone
(`HadronSubstrate.CausalCone`). The cone cardinality is a geometric count; it does not construct
the nucleon's occupied services, a six-pillar whole or a price allocation. Calling the same
geometry a reach constraint (Margin) and held region (Capacity) does not justify paying for it
twice. The `-πD` residual is the closed composite's covering (`HadronAction.HadronForm`,
`base_residual_pair_covering`).

-/

noncomputable section

open HadronSubstrate
namespace HadronConstants.NucleonBase

open Finset
open E8Substrate.E8Values E8Substrate.OccupancyCost
open HadronSubstrate.CausalCone

/-- **The nucleon base holds the causal cone.** `base = Δ² − πD − 1/D` with `Δ²` the
one-cycle causal-cone count, so the nucleon's leading room is the cone, not an independent
integer. Pillars: the hold `Δ²` is Capacity (the cone sets its shape), `−πD` the covering is a
Protocol saving, `−1/D` the reference is a Rule-1 credit. -/
theorem base_eq_causalCone :
    HadronConstants.CompositeMasses.base =
      (causalCone : ℝ) - Real.pi * (D : ℝ) - 1 / (D : ℝ) := by
  unfold causalCone HadronConstants.CompositeMasses.base
  rw [E8Substrate.PersistenceCounts.causal_cone_card Delta, Nat.cast_pow]

/-- **The proton mass is the causal-cone base minus the pillar costs.** -/
theorem proton_eq_causalCone :
    HadronConstants.CompositeMasses.proton =
      (causalCone : ℝ) - Real.pi * (D : ℝ) - 1 / (D : ℝ) +
        (sigma : ℝ) * E8Substrate.tollTerm E8Substrate.baseline -
          E8Substrate.marginTerm E8Substrate.baseline / (chi : ℝ) -
            E8Constants.Values.alpha * ((D : ℝ) + 1 / (D : ℝ)) := by
  unfold HadronConstants.CompositeMasses.proton
  rw [base_eq_causalCone]

/-- The shared base counts cone events. The two corrections remain in the residual. -/
def baseFootprint : Footprint :=
  { events := causalCone
    residual := -Real.pi * (D : ℝ) - 1 / (D : ℝ) }

theorem base_eq_cost : HadronConstants.CompositeMasses.base = cost baseFootprint := by
  rw [base_eq_causalCone]
  have event_cost (n : ℕ) (r : ℝ) : cost { events := n, residual := r } = (n : ℝ) + r := by
    simp [cost]
  rw [baseFootprint, event_cost]
  ring

/-- Add the whole proton Toll charge. The fractional Margin term stays in the residual. -/
def protonFootprint : Footprint :=
  baseFootprint.add
    { toll := sigma
      residual := -E8Substrate.marginTerm E8Substrate.baseline / (chi : ℝ) -
        E8Constants.Values.alpha * ((D : ℝ) + 1 / (D : ℝ)) }

/-- Add the neutron Toll, Margin, and boundary entries to the shared base. -/
def neutronFootprint : Footprint :=
  baseFootprint.add
    { toll := (sigma : ℤ) - (chi : ℤ)
      margin := -1
      residual := (sigma : ℝ) / 2 }

theorem proton_eq_cost : HadronConstants.CompositeMasses.proton = cost protonFootprint := by
  rw [HadronConstants.CompositeMasses.proton, protonFootprint, cost_add, ← base_eq_cost]
  simp [cost]
  ring

theorem neutron_eq_cost : HadronConstants.CompositeMasses.neutron = cost neutronFootprint := by
  rw [HadronConstants.CompositeMasses.neutron, neutronFootprint, cost_add, ← base_eq_cost]
  simp [cost]
  ring

end HadronConstants.NucleonBase
