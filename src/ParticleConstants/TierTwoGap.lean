import ParticleConstants.BoundaryInterface
/-!
# A has no fresh tier-two coordinate

The coordinates first regulated at tier two are the boundary family, which C owns, so A adds no
fresh coordinate at tier two (`A_has_no_fresh_two`). A tier-two record keeps A's line
(`Localization.line_inside_area`); its area is C's carried subsystem
(`ParticleConstants.MassHop.third_area`, `Localization.carried_suppression`).
-/
noncomputable section
namespace ParticleConstants.TierTwoGap
open ParticleAction
open Finset E8Substrate E8Substrate.E8Values SupportDimension CorrectionsII BoundaryCredits

def AIncrement (n : ℕ) : Finset Coordinate := earliest n\boundaries

theorem A_has_no_fresh_two : fresh channels AIncrement 2=∅ := by decide +kernel

end ParticleConstants.TierTwoGap
