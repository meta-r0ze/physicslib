import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-!
# Colour landings of a quark–antiquark pair

A pair's colour state is a pair of colour indices `(c, c')`. Colour refresh is required per
coloured payload (E8Constants `GaugeLedgers`: one refresh per distinct required resource, the 12
coloured channels), and a colour event is an axis exchange (E8Constants `CarrierActions.colour`;
no irrational colour turn, ParticleConstants SCOPE "Colour disturbance contract").

* `per_payload_reaches_all`: with one exchange on each payload, every colour state of the pair is
  reached from every other. The reachable set is all `3 × 3 = 9` states, the held-state count of
  E8Action `PairSubRecord.quark_antiquark_held_on_nine`.
* `common_exchange_splits`: a single exchange applied to both payloads at once keeps
  `c = c'` fixed, so it splits the nine states into 3 and 6 and reaches neither from the other.

Use (lead, ParticleSubstrate TODO "Registration step word"): a held reading must be
re-established on every reachable landing, and each distinct landing is one registered event
(`PersistenceMechanics.TickRegistration`). Per-payload refresh is what makes that count 9.
-/

namespace HadronSubstrate.ColourReturns

/-- One axis exchange on each payload of the pair. -/
def perPayload (a b c d : Fin 3) (p : Fin 3 × Fin 3) : Fin 3 × Fin 3 :=
  (Equiv.swap a b p.1, Equiv.swap c d p.2)

/-- One axis exchange applied to both payloads. -/
def common (a b : Fin 3) (p : Fin 3 × Fin 3) : Fin 3 × Fin 3 :=
  (Equiv.swap a b p.1, Equiv.swap a b p.2)

/-- **Per-payload exchanges reach all nine states** in one step. -/
theorem per_payload_reaches_all :
    ∀ p q : Fin 3 × Fin 3, ∃ a b c d : Fin 3, perPayload a b c d p = q := by
  decide +kernel

/-- **A common exchange preserves `c = c'`**: equal and unequal colour pairs never meet. -/
theorem common_exchange_splits (a b : Fin 3) (p : Fin 3 × Fin 3) :
    ((common a b p).1 = (common a b p).2 ↔ p.1 = p.2) := by
  simp [common]

end HadronSubstrate.ColourReturns
