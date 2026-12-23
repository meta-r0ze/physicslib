import E8Action.Machine.WalkReferenceProtocol
import E8Action.Machine.WalkReferenceCycle
import E8Constants.BudgetReadout

/-!
# The finite walk protocol, read against the scalar ledger

Paper II now has a complete finite protocol (`WalkReferenceProtocol`, `WalkReferenceCycle`): one
`γ` coupling exchanges live and record packets losslessly, forward preparation forces the
quarter pulse, `N` prepared references support `N` closed trials, and every named operation is
priced. Three consequences for Paper III's ledger `(B − 1/43)/23`:

* `maintained_exactly` (reference persistence on a closed ring): on a ring of `R+1` cells with
  prepared records, the reference at the coupling site is restored on each of the first `R+1`
  trials (`ring_restores`); on trial `R+2` a non-reference old packet returns (`finite_horizon`).
  A closed finite region maintains a drifting reference for a bounded time; indefinite
  persistence needs an open supply of clean records.
* `step_price` counts four named operations including one coupling.
  `preparation_in_direction_units` evaluates a seed preparation in response
  units. Neither determines which costs enter the net gain account.
-/

noncomputable section
namespace E8Constants.WalkTrials
open E8Action WalkReferenceCycle

/-- **A closed ring maintains the reference for exactly its record count.** -/
theorem maintained_exactly (R : ℕ) (s : State (Fin (R+1))) (reference : WalkReferenceCoupling.Doublet)
    (hr : ∀ x, (s x).2 = reference) (hold : (s ((finRotate (R+1))⁻¹ 0)).1 ≠ reference) :
    (∀ t, 0 < t → t ≤ R + 1 → (((advance 0 (finRotate (R+1)))^[t] s) 0).1 = reference) ∧
      (((advance 0 (finRotate (R+1)))^[R+2] s) 0).1 ≠ reference :=
  ⟨fun t h0 h1 => ring_restores R t h0 h1 s reference hr, finite_horizon R s reference hold⟩

/-- The preparation price in units of one direction's response. -/
theorem preparation_in_direction_units :
    E8Action.CommonResponse.stateFlag WalkReferenceCoupling.preparation WalkReferenceCoupling.seed /
      (1 / 2) = 1 - Real.cos (Real.pi / 4) := by
  rw [WalkReferenceCoupling.preparation_response]; ring

end E8Constants.WalkTrials

