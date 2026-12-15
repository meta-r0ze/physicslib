import ParticleAction.ProtocolInventory

/-!
# The tier type

`Tier = Fin 4`: the four geometric tiers, a point (`Δ⁰`), a line (`Δ¹`), an area (`Δ²`) and the
budget level (ParticleConstants `MassHop.declared_tier_sets`: leptons and down quarks `0, 1, 2`, up quarks
`0, 2, 3`). This is the canonical tier type of the tower.

Decay labels live on the signed catalogue (`CatalogueSelection.Allowed`), whose conjugate entry is
the record on the `-E` branch (`CatalogueRecords.conjugate_record`); vertex conservation is
`CatalogueRecords.weak_vertex_allowed`.
-/

noncomputable section
namespace ParticleAction.ProtocolDynamics
open ParticleAction.ProtocolInventory

/-- The four tiers: a point, a line, an area, and the budget level above the last support dimension
(ParticleConstants `SupportDimension.no_support_dimension_three`). Leptons and down quarks hold `0, 1, 2`, up
quarks `0, 2, 3`. -/
abbrev Tier := Fin 4

theorem tier_card : Fintype.card Tier = 4 := by decide

/-- A base protocol at a tier, the row key of the status ledgers (`TierLedger`,
`ChannelStatusLedger`). It carries no conjugation label; decay labels are on the signed catalogue. -/
abbrev State := BaseProtocol × Tier


end ParticleAction.ProtocolDynamics
