import E8Substrate.E8Values
import E8Substrate.PersistenceCounts
import Mathlib.Tactic

/-!
# The one-cycle causal cone

The number of integer events `(t, x)` with `t < Δ` and `|x| ≤ t` is `Δ²`
(`E8Substrate.PersistenceCounts.causal_cone_card`). This is a substrate count. A closed composite
holds it (`HadronConstants.CompositeTemplate.hold`); the proposed nucleon base reads its leading term from it
(`HadronConstants.NucleonBase`). The count itself does not price any service.
-/

namespace HadronSubstrate.CausalCone

open Finset
open E8Substrate.E8Values

/-- The number of causal-cone events in one cycle, `{(t, x) : t < Δ, |x| ≤ t}`. -/
def causalCone : ℕ :=
  ∑ t ∈ range Delta, (Icc (-(t : ℤ)) t).card

/-- **The causal cone of one cycle has `Δ²` events.** The cone is the reach of one cycle (a
Margin constraint on where work can be). A closed hold books these events as Capacity, as the tau
row books its carried area `Δ²` (ParticleConstants `RowTemplate`, column A). -/
theorem causalCone_eq_sq : causalCone = Delta ^ 2 :=
  E8Substrate.PersistenceCounts.causal_cone_card Delta

theorem causalCone_eq : causalCone = 1849 := by
  rw [causalCone_eq_sq, E8Substrate.E8Values.Delta_eq]
  norm_num

end HadronSubstrate.CausalCone
