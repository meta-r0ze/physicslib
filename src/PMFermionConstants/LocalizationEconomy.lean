import PMFermionConstants.LocalizationProvision

/-!
# Execution-event Economy and optional parent-funded credits

Empty coordinate admission and empty executed regulation are different tests.
Canonical EconomyUnpricedEmpty now takes actual event increments; the older
coordinate specialization is explicitly an admission-price theorem. An
expanding unlocalized region has new coordinate-event instances even if all
coordinate names were introduced at zero. This reconciles the Economy rule
with a recurring colour regulation provision, without redefining fresh/k.
-/
noncomputable section
namespace PMFermionConstants.Localization
open PMElementaryParticles
open Finset PMSubstrate PMSubstrate.E8Values
open PersistencePremises.CausalCones PMSubstrate.ImpedanceTerms SectorCurrency SupportDimension

/-- A new executed instance, not a newly introduced coordinate name. -/
def newRegulationEvents {C : Type*} [DecidableEq C] (coordinates : Finset C)
 (reg : C → Tier → Finset Event) (i j : Tier) :=
 regulationEvents coordinates reg j\regulationEvents coordinates reg i

theorem colour_enlargement_nonempty {shape : Shape} {reg : Fin D → Tier → Finset Event}
 (h : LocalizationByBoundary shape none (fun _ => 0) reg) :
 (newRegulationEvents univ reg 0 1).Nonempty := by
 have h0 := regulation_event_card univ reg 0
 have h1 := regulation_event_card univ reg 1
 rw [colour_provision h 0,(cone_counts shape).1,mul_one] at h0
 rw [colour_provision h 1,(cone_counts shape).2.1] at h1
 by_contra hn
 have he : newRegulationEvents univ reg 0 1=∅ := not_nonempty_iff_eq_empty.1 hn
 have hs := sdiff_eq_empty_iff_subset.1 he
 have hc := card_le_card hs
 rw [h0,h1] at hc
 norm_num [D_eq,Delta_eq] at hc

theorem no_new_names_but_new_events {shape : Shape} {reg : Fin D → Tier → Finset Event}
 (h : LocalizationByBoundary shape none (fun _ => 0) reg)
 (names : ℕ → Finset (Fin D)) (h0 : names 0=univ) :
 (names 1\(range 1).biUnion names).card=0 ∧ (newRegulationEvents univ reg 0 1).Nonempty :=
 ⟨(RegulationForcing.colour_fresh_not_constant names h0).2 1 (by norm_num),colour_enlargement_nonempty h⟩

theorem event_economy {E : Type*} (events : ℕ → Finset E) :
 RegulationForcing.EconomyUnpricedEmpty events (fun n => ((events n).card:ℝ)) := by
 intro n he
 simp [he]

theorem positive_execution_price {E : Type*} (events : Finset E) (h : events.Nonempty) : 0<(events.card:ℝ) := by
 exact_mod_cast card_pos.2 h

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

theorem executed_events_nested {C : Type*} [DecidableEq C] {shape : Shape} {boundary : Option ClosedSurface}
 {support : C → Tier} {reg : C → Tier → Finset Event}
 (h : LocalizationByBoundary shape boundary support reg) (coordinates : Finset C)
 {i j : Tier} (hij : i≤j) : regulationEvents coordinates reg i⊆regulationEvents coordinates reg j := by
 intro e he
 have hm := mem_sigma.1 he
 exact mem_sigma.2 ⟨hm.1,regions_nested h hij e.1 hm.2⟩

/-- The OLD coordinate-only interpretation cannot price these new spatial
services: it would force their strictly positive price to zero. -/
theorem coordinate_price_conflict {shape : Shape} {reg : Fin D → Tier → Finset Event}
 (h : LocalizationByBoundary shape none (fun _ => 0) reg)
 (names : ℕ → Finset (Fin D)) (h0 : names 0=univ) :
 ¬RegulationForcing.EconomyUnpricedEmpty (fun n => names n\(range n).biUnion names)
   (fun _ => ((newRegulationEvents univ reg 0 1).card:ℝ)) := by
 intro he
 have hz := (RegulationForcing.colour_fresh_not_constant names h0).2 1 (by norm_num)
 have hzero := he 1 (card_eq_zero.1 hz)
 have hp := positive_execution_price _ (colour_enlargement_nonempty h)
 linarith

/-- Positive additive valuation for a single unit event per execution. -/
def unitEventCost {E : Type*} [DecidableEq E] : SectorMap.ReferenceCost E where
 value s := s.card
 empty := by simp
 additive := by intro a b h; rw [card_union_of_disjoint h,Nat.cast_add]
 primitive_nonneg := by intro x; positivity

/-- Existing parent-credit construction, in canonical event units. Actual
physical use needs NestedFundingIdentification, not just this arithmetic. -/
def creditedAccount {C : Type*} [DecidableEq C] (coordinates : Finset C)
 (reg : C → Tier → Finset Event) (i j : Tier) :=
 RegulationForcing.parentCreditLedger unitEventCost
   (regulationEvents coordinates reg i) (regulationEvents coordinates reg j)

theorem credited_value {C : Type*} [DecidableEq C] (coordinates : Finset C)
 (reg : C → Tier → Finset Event) (i j : Tier) :
 (creditedAccount coordinates reg i j).value=
 (provision coordinates reg j:ℝ)-(provision coordinates reg i:ℝ) := by
 rw [creditedAccount,RegulationForcing.parent_credit_value]
 simp only [unitEventCost,regulation_event_card]

theorem credited_account_consistent {C : Type*} [DecidableEq C] {shape : Shape} {boundary : Option ClosedSurface}
 {support : C → Tier} {reg : C → Tier → Finset Event}
 (h : LocalizationByBoundary shape boundary support reg) (coordinates : Finset C)
 {i j : Tier} (hij : i≤j) : 0≤(creditedAccount coordinates reg i j).value :=
 RegulationForcing.parent_credit_nonnegative _ _ _ (executed_events_nested h coordinates hij)

/-- Optional parent-funded lower-account credits, not the bare regulation
floor. Choosing them as a physical ledger needs the ownership/funding contract. -/
theorem isolated_credited_variant {shape : Shape} {boundary : Option ClosedSurface}
 {reg : Coordinate → Tier → Finset Event}
 (h : LocalizationByBoundary shape boundary leptonSupport reg) (hb : boundary.isSome=true) :
 (creditedAccount leptonCoordinates reg 0 1).value=(sigma:ℝ)*Delta ∧
 (creditedAccount leptonCoordinates reg 1 2).value=(chi:ℝ)*Delta^2 := by
 have hp := isolated_provisions h hb
 constructor
 · rw [credited_value,hp.2.1,hp.1]
   push_cast
   ring
 · rw [credited_value,hp.2.2,hp.2.1]
   push_cast
   ring

/-- Pure net credit and an UNREDUCED physical mass floor cannot both be the
whole mass without another provision compensating the credit. -/
theorem floor_credit_conflict {mass raw credit : ℝ}
 (hf : raw≤mass) (hc : 0<credit) (hm : mass=raw-credit) : False := by linarith

end PMFermionConstants.Localization
