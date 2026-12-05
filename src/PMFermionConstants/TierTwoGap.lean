import PMFermionConstants.BoundaryInterface

/-!
# A has no fresh tier-two coordinate

The old forced tier-two layer is exactly the boundary family now assigned to C
(`old_layer_is_interface_family`), so A adds no fresh coordinate at tier two
(`A_has_no_fresh_two`) and cannot keep that layer disjointly
(`old_layer_cannot_be_disjoint_A`). A tier-two record keeps A's line
(`Localization.line_inside_area`); its area is C's carried subsystem
(`MassHop.third_area`, `Localization.carried_suppression`).
-/
noncomputable section
namespace PMFermionConstants.TierTwoGap
open PMElementaryParticles
open Finset PMSubstrate PMSubstrate.E8Values SupportDimension CorrectionsII BoundaryCredits

def AIncrement (n : ℕ) : Finset Coordinate := earliest n\boundaries

theorem old_layer_is_interface_family : earliest 2=boundaries := P3_fresh_two

theorem A_has_no_fresh_two : fresh channels AIncrement 2=∅ := by decide +kernel

/-- Disjoint A/C ownership cannot keep the same old boundary layer in A. -/
theorem old_layer_cannot_be_disjoint_A {layer : Finset Coordinate}
 (h : layer=earliest 2) : ¬Disjoint layer boundaries := by
 rw [h,old_layer_is_interface_family]
 have hn : boundaries.Nonempty := by decide +kernel
 exact fun hd => hn.ne_empty (disjoint_self.1 hd)

end PMFermionConstants.TierTwoGap
