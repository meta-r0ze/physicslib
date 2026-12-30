import HadronAction.HadronForm

/-!
# The cover of a proton and a neutron taken as one whole

`HadronForm` counts the rest slots and the returns of the cover for a list of quarks. Here the list is that of a proton and a neutron together.

* `merged`: as one whole it closes, and **one u quark has no rest slot**, so one part moves. `apart`: two wholes have four returns of the cover, and one has two.
-/

namespace HadronTransfer.JointCover
open HadronSubstrate Composite HadronAction.HadronForm

/-- Supplying one common rest-slot inventory instead of two. -/
theorem merged :
    excess (proton ++ neutron) false 0 = 1 ∧ excess (proton ++ neutron) false 1 = 0 ∧
    netCover (proton ++ neutron) true = 4 ∧ netCover (proton ++ neutron) false = 6 ∧
    Closes (proton ++ neutron) ∧ lineParts (proton ++ neutron) = 0 := by decide +kernel

theorem apart :
    excess proton false 0 + excess neutron false 0 = 0 ∧
    (coverReturns proton).card + (coverReturns neutron).card = 4 ∧
    (coverReturns (proton ++ neutron)).card = 2 := by
  rw [proton_no_excess, neutron_no_excess, closed_cover_returns proton_closes,
    closed_cover_returns neutron_closes, closed_cover_returns merged.2.2.2.2.1]
  decide
end HadronTransfer.JointCover
