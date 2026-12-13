import E8Substrate.E8Values
import Mathlib.Data.Finset.Card

/-!
# Canonical carrier direction register

Moved from PMHadronConstants.StrangeCarrier so elementary carriers and composites
use one definition. The structural register has sigma directions. A point
register is a singleton; a line register is the whole direction space by
DEFINITION. Identifying an actual carrier with the full line register, and
identifying its slots with independent phase-carrying lines, are physical
admissions. Cardinality alone supplies neither occupation nor a refresh rate.
-/
namespace E8Constants.CarrierDirectionRegister
open Finset E8Substrate.E8Values

abbrev directions : ℕ := sigma
abbrev Direction : Type := Fin directions

def directionRegister (line : Bool) : Finset Direction :=
 if line then univ else {⟨0,by decide +kernel⟩}

theorem directionRegister_card (line : Bool) :
    (directionRegister line).card = if line then directions else 1 := by
 cases line <;> decide +kernel

theorem line_register_card : (directionRegister true).card=directions := by
 rw [directionRegister_card]
 simp

end E8Constants.CarrierDirectionRegister
