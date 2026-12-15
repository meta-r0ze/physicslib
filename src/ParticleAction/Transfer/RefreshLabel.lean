import E8Constants.CarrierActions
import E8Action.SignFlip

/-!
# The weak refresh keeps the label

`E8Constants.CarrierActions.weak` is the sign exchange on the reference's sector and the identity on
the other (`refresh_is_sign`, `refresh_fixes_other`).

* `refresh_keeps_class`: the sign exchange maps vector-class carriers to vector-class carriers
  (`negative_valid`); no carrier changes glue class.
* `refresh_same_axis`: it keeps every carrier's axis; by `CarrierActions.same_axis_iff` the sign is
  the only such move, so the sign is the doublet index and the refresh exchanges doublet partners.
* `refresh_keeps_label`: as a glue move the flip `x ↦ −x` is in the trivial class
  (`E8Action.SignFlip`), so on every generation state it keeps the label.

So the weak refresh changes the protocol (doublet position: up ↔ down, `ν ↔ e`) and never the
label. In particular it does not supply `EventTransfer.J`'s in-cycle entry `κ₀` (labels `2 → 1`),
which needs a single-wall shift by the nontrivial vector class (`ParticleAction.Transfer.GenerationCurrent`). Where that
change comes from, if anywhere at the event level, is ParticleTransfer TODO (native event admission).
-/

namespace ParticleAction.Transfer.RefreshLabel
open E8Constants.CarrierActions E8Constants.CarrierRepresentation E8Action.GenerationSector

/-- **The refresh is the sign exchange on the reference's sector.** -/
theorem refresh_is_sign (v : V) : weak (Sum.inl v) = Sum.inl (signExchange v) := rfl

/-- **The other sector is fixed.** -/
theorem refresh_fixes_other (v : V) : weak (Sum.inr v) = Sum.inr v := rfl

/-- **No carrier changes class**: the image of a vector-class carrier is vector-class. -/
theorem refresh_keeps_class (v : V) : E8Action.CarrierEvents.valid 0 (signExchange v).1 :=
  negative_valid v

/-- **The refresh keeps every carrier's axis**: it is the doublet exchange. -/
theorem refresh_same_axis (v : V) :
    ∀ i, (coord v i ≠ 0 ↔ coord (signExchange v) i ≠ 0) :=
  (same_axis_iff v (signExchange v)).2 (Or.inr rfl)

/-- **The refresh keeps the label**: a sign flip is a trivial-class glue move. -/
theorem refresh_keeps_label : ∀ b c : E8Substrate.Glue, IsGen b c →
    E8Action.GenerationLabel.label (-b) c = E8Action.GenerationLabel.label b c :=
  fun b c h => (E8Action.SignFlip.flip_keeps_state b c h).2

/-- **It is not a label change**: no nontrivial single-wall shift gives the flipped class. -/
theorem refresh_not_label_change : ∀ b a : E8Substrate.Glue, a ≠ 0 → b + a ≠ -b :=
  E8Action.SignFlip.flip_not_label_change

end ParticleAction.Transfer.RefreshLabel
