import PMFermionConstants.LocalizationProvision
/-!
# Nested regions and the unit event cost

`regions_nested`, `line_inside_area`: lower-tier held regions lie inside higher ones.
`unitEventCost`: one coordinate-site execution costs one event.
-/
noncomputable section
namespace PMFermionConstants.Localization
open PMElementaryParticles
open Finset PMSubstrate PMSubstrate.E8Values
open PersistencePremises.CausalCones PMSubstrate.ImpedanceTerms SectorCurrency SupportDimension

theorem regions_nested {C : Type*} {shape : Shape} {boundary : Option ClosedSurface}
 {support : C → Tier} {reg : C → Tier → Finset Event}
 (h : LocalizationByBoundary shape boundary support reg) {i j : Tier} (hij : i≤j) (c : C) :
 reg c i⊆reg c j := by
 rw [h c i,h c j]
 by_cases hi : support c ≤ i
 · have hj := hi.trans hij
   cases hb : boundary.isSome
   · simpa [geometricRegion,hi,hj,hb] using held_monotone shape hij
   · simp [geometricRegion,hi,hj,hb]
 · simp [geometricRegion,hi]

/-- **A tier-two record still holds its line.** A's region at tier two contains its tier-one
region, so the tau row keeps A's line `sigma Delta` exactly as mu (A adds no fresh tier-two
coordinate, `TierTwoGap.A_has_no_fresh_two`). -/
theorem line_inside_area {C : Type*} {shape : Shape} {boundary : Option ClosedSurface}
 {support : C → Tier} {reg : C → Tier → Finset Event}
 (h : LocalizationByBoundary shape boundary support reg) (c : C) : reg c 1⊆reg c 2 :=
 regions_nested h (by decide) c

/-- Positive additive valuation for a single unit event per execution. -/
def unitEventCost {E : Type*} [DecidableEq E] : SectorMap.ReferenceCost E where
 value s := s.card
 empty := by simp
 additive := by intro a b h; rw [card_union_of_disjoint h,Nat.cast_add]
 primitive_nonneg := by intro x; positivity

end PMFermionConstants.Localization
