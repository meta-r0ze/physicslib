import E8Constants.CarrierDirectionRegister
import E8Substrate.TollFilters
import Mathlib.Tactic

/-!

# Direction-register counts and a proposed meson cell coefficient

`lineFootprint_eq` counts the image of an injective placement of `directions` labels.
`lineFootprint_compl` counts its complement. These finite-register facts supply no demand,
phase, duration or service occupancy. A support tier called "line" is not necessarily one
principal-phase line; the strange FC row exceeds that budget under the row/phase identification.

`mesonOccupancy` retains the proposed coefficient `chi + directions * line` used to describe
the pion/kaon cell ledgers. The physical admission of a full direction-register occupation,
its currency, common tick and mapping to constituent records remain inputs. The theorem
`mesonOccupancy_eq_register` restates the formula through the canonical register; it is not
an occupation selection theorem.
-/

namespace PMHadronConstants.StrangeCarrier

open Finset
open E8Substrate.E8Values

open E8Constants.CarrierDirectionRegister

/-- Proposed colour-singlet base coefficient `chi`; its physical allocation is separate. -/
abbrev singletBase : ℕ := chi

/-- A line carrier embeds the `σ` interaction directions into the address cycle; the addresses it
holds are the image. -/
def lineFootprint {R : ℕ} (e : Fin directions → Fin R) : ℕ := (univ.image e).card

/-- **A line carrier holds `σ` addresses.** An injective placement of the interaction directions
occupies exactly `σ` of them. -/
theorem lineFootprint_eq {R : ℕ} (e : Fin directions → Fin R) (he : Function.Injective e) :
    lineFootprint e = directions := by
  unfold lineFootprint
  rw [card_image_of_injective _ he, card_univ, Fintype.card_fin]

/-- **Line footprint = Protocol's `σ`, with `R_M − σ` left residual.** The `σ` addresses a line
carrier holds are exactly the ones `residual_card` removes from the `R_M` cycle, leaving
`R_M − σ = 167` for Protocol to coordinate. -/
theorem lineFootprint_compl {R : ℕ} (e : Fin directions → Fin R) (he : Function.Injective e) :
    (univ \ univ.image e).card = R - directions :=
  E8Substrate.TollFilters.residual_card e he

/-- Meson occupancy: the colour-singlet base plus the line carriers' direction footprints. -/
def mesonOccupancy (line : ℕ) : ℕ := singletBase + directions * line

theorem pion_occupancy : mesonOccupancy 0 = 2 := by decide

theorem kaon_occupancy : mesonOccupancy 1 = 7 := by decide

/-- **Occupied + residual = the cycle.** The `σ` addresses a line carrier holds plus Protocol's
residual fill the `R_M` cycle. -/
theorem occupied_add_residual : directions + (RM - directions) = RM := by decide

/-- The residual address count Protocol coordinates among. -/
theorem residual_eq : RM - directions = 167 := by decide

/-! ## Canonical direction register

E8Constants.CarrierDirectionRegister now owns the finite direction space,
point/line register and cardinality proofs. Full-register occupation by a
physical carrier remains the named line-carrier premise. The equality below
restates the declared meson occupancy through that register; it does not
select an occupied particle or its clock/phase execution. -/

/-- The meson occupancy is the singlet base plus `line` line-carrier direction registers. -/
theorem mesonOccupancy_eq_register (line : ℕ) :
    mesonOccupancy line = singletBase + (directionRegister true).card * line := by
  rw [line_register_card]
  rfl

end PMHadronConstants.StrangeCarrier
