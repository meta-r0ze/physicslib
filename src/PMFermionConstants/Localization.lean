import PMFermionConstants.NestedAccounting

/-!
# Where an already-admitted deviation is regulated

Use the existing four Tier labels, not a new cutoff. All held regions are
canonical CausalCones embedded in the common two-spatial-coordinate ambient
space. Tier zero is a point, one is a worldline, two a time/space area; tier
three uses the existing two-spatial-dimensional cone, never Delta cubed by
assumption. The generation-floor map below is a separate physical input.

LocalizationByBoundary: an active coordinate of an owned defect is regulated on
its support-dimensional sub-cone (forced: `localized_of_support_and_economy`);
without an owned boundary it is regulated over the whole held cone once nothing confines it
(`delocalized_of_unconfined`; for colour this is `ColourLocalization.colour_localization`).
The held cones are spacetime cones of one cycle; `ColourLocalization.embed` places them in the D4
lattice. Support typing and WHEN a coordinate
is admitted remain the earlier forcing model. Colour uses its admitted D-axis
frame, all active from zero, not fresh labels at every tier. Storage of the
reference is a separate single-cell state (proved compatible downstream).
-/
noncomputable section
namespace PMFermionConstants.Localization
open PMElementaryParticles
open Finset PMSubstrate PMSubstrate.E8Values
open PersistencePremises.CausalCones
open PMSubstrate.ImpedanceTerms
open SupportDimension
abbrev Tier := ProtocolDynamics.Tier
abbrev Event := ℕ × Coordinates 2

def origin : Event := (0,(0,(0,())))

def lineCone (shape : Shape) (period : ℕ) : Finset Event :=
 ((cone shape 0 period).image (RegulationForcing.zeroEmbed 0)).image (RegulationForcing.zeroEmbed 1)
def areaCone (shape : Shape) (period : ℕ) : Finset Event :=
 (cone shape 1 period).image (RegulationForcing.zeroEmbed 1)

theorem line_card (shape : Shape) (period : ℕ) : (lineCone shape period).card=period := by
 rw [lineCone,card_image_of_injective _ (RegulationForcing.zeroEmbed_injective 1),
   card_image_of_injective _ (RegulationForcing.zeroEmbed_injective 0),cone_zero]

theorem area_card (shape : Shape) (period : ℕ) : (areaCone shape period).card=period^2 := by
 rw [areaCone,card_image_of_injective _ (RegulationForcing.zeroEmbed_injective 1),cone_one]

theorem cone_chain (shape : Shape) (period : ℕ) (hp : 0<period) :
 ({origin} : Finset Event)⊆lineCone shape period ∧
 lineCone shape period⊆areaCone shape period ∧ areaCone shape period⊆cone shape 2 period := by
 refine ⟨?_,image_mono (RegulationForcing.zeroEmbed 1) (RegulationForcing.cone_events_nested shape 0 period),
   RegulationForcing.cone_events_nested shape 1 period⟩
 apply singleton_subset_iff.2
 refine mem_image.2 ⟨RegulationForcing.zeroEmbed 0 (0,()),?_,rfl⟩
 refine mem_image.2 ⟨(0,()),?_,rfl⟩
 exact (mem_cone shape 0 period 0 ()).2 ⟨hp,by simp [radius]⟩

/-- One canonical geometric count: this is only an adapter to TierLedger's
geometry function, not its declared multiplicities or a mass definition. -/
abbrev coneCount (shape : Shape) (n : Tier) : ℕ := TierLedger.tierConeCount shape n

def heldAt (shape : Shape) (period : ℕ) (n : Tier) : Finset Event :=
 if n=0 then {origin} else if n=1 then lineCone shape period else
 if n=2 then areaCone shape period else cone shape 2 period

def held (shape : Shape) (n : Tier) : Finset Event := heldAt shape Delta n

theorem held_card (shape : Shape) (n : Tier) : (held shape n).card=coneCount shape n := by
 fin_cases n
 · rfl
 · change (lineCone shape Delta).card=TierLedger.tierConeCount shape TierLedger.t1
   rw [TierLedger.tier_count_one,cone_zero]
   exact line_card _ _
 · change (areaCone shape Delta).card=TierLedger.tierConeCount shape TierLedger.t2
   rw [TierLedger.tier_count_two,cone_one]
   exact area_card _ _
 · change (cone shape 2 Delta).card=TierLedger.tierConeCount shape TierLedger.t3
   exact (TierLedger.tier_count_three shape).symm

theorem cone_counts (shape : Shape) :
 coneCount shape 0=1 ∧ coneCount shape 1=Delta ∧ coneCount shape 2=Delta^2 := by
 refine ⟨rfl,?_,?_⟩
 · change TierLedger.tierConeCount shape TierLedger.t1=Delta
   rw [TierLedger.tier_count_one,cone_zero]
 · change TierLedger.tierConeCount shape TierLedger.t2=Delta^2
   rw [TierLedger.tier_count_two,cone_one]

theorem heldAt_monotone (shape : Shape) (period : ℕ) (hp : 0<period)
 {i j : Tier} (h : i≤j) : heldAt shape period i⊆heldAt shape period j := by
 have hc := cone_chain shape period hp
 fin_cases i <;> fin_cases j
 · exact subset_rfl
 · change ({origin} : Finset Event)⊆lineCone shape period
   exact hc.1
 · change ({origin} : Finset Event)⊆areaCone shape period
   exact hc.1.trans hc.2.1
 · change ({origin} : Finset Event)⊆cone shape 2 period
   exact hc.1.trans (hc.2.1.trans hc.2.2)
 · norm_num at h
 · exact subset_rfl
 · change lineCone shape period⊆areaCone shape period
   exact hc.2.1
 · change lineCone shape period⊆cone shape 2 period
   exact hc.2.1.trans hc.2.2
 · norm_num at h
 · norm_num at h
 · exact subset_rfl
 · change areaCone shape period⊆cone shape 2 period
   exact hc.2.2
 · norm_num at h
 · norm_num at h
 · norm_num at h
 · exact subset_rfl

theorem held_monotone (shape : Shape) {i j : Tier} (h : i≤j) : held shape i⊆held shape j :=
 heldAt_monotone shape Delta (by norm_num [Delta_eq]) h

def geometricRegion {C : Type*} (shape : Shape) (boundary : Option ClosedSurface)
 (support : C → Tier) (c : C) (n : Tier) : Finset Event :=
 if support c≤n then if boundary.isSome then held shape (support c) else held shape n else ∅

/-- [Named localization premise] Regulation of deviations, NOT reference
storage. Inactive coordinates have no regulation region. -/
def LocalizationByBoundary {C : Type*} (shape : Shape) (boundary : Option ClosedSurface)
 (support : C → Tier) (reg : C → Tier → Finset Event) : Prop :=
 ∀ c n,reg c n=geometricRegion shape boundary support c n

theorem geometric_localization {C : Type*} (shape : Shape) (boundary : Option ClosedSurface) (support : C → Tier) :
 LocalizationByBoundary shape boundary support (geometricRegion shape boundary support) := fun _ _ => rfl

/-- **Localization with an owned boundary is forced.** Three readings, each already in the registry:
a coordinate not yet admitted is not regulated (`hpre`); once admitted, its region is a held cone
that holds its support dimension (`hrule`: held regions are the cones, `SupportRule`); and it is no
larger than the cone of its support dimension (`hmin`: `MinimalHeld`, Economy). Then the region is
exactly the support-dimensional cone, which is `LocalizationByBoundary` with a boundary. The case
without an owned boundary (colour) is not covered here. -/
theorem localized_of_support_and_economy {C : Type*} {S : ClosedSurface} (shape : Shape)
    (support : C → Tier) (reg : C → Tier → Finset Event)
    (hpre : ∀ c n, ¬ support c ≤ n → reg c n = ∅)
    (hrule : ∀ c n, support c ≤ n → ∃ k, support c ≤ k ∧ reg c n = held shape k)
    (hmin : ∀ c n, support c ≤ n → reg c n ⊆ held shape (support c)) :
    LocalizationByBoundary shape (some S) support reg := by
 intro c n
 by_cases hs : support c ≤ n
 · obtain ⟨k, hk, he⟩ := hrule c n hs
   have h2 : held shape (support c) ⊆ reg c n := by rw [he]; exact held_monotone shape hk
   simp only [geometricRegion, hs, Option.isSome_some, ↓reduceIte]
   exact Finset.Subset.antisymm (hmin c n hs) h2
 · simp only [geometricRegion, hs, ↓reduceIte]
   exact hpre c n hs

/-- **Localization without an owned boundary.** If nothing confines a coordinate (`hspread`: its
regulation reaches every held event at its tier) and its region is a held cone no later than its
tier (`hrule`), the region is the whole held cone: `LocalizationByBoundary` with no boundary. For
colour the spread is derived in `ColourLocalization.colour_localization` (the field on every shell,
EP `ColourConfinement.coloured_support_unbounded`). -/
theorem delocalized_of_unconfined {C : Type*} (shape : Shape) (support : C → Tier)
    (reg : C → Tier → Finset Event)
    (hpre : ∀ c n, ¬ support c ≤ n → reg c n = ∅)
    (hrule : ∀ c n, support c ≤ n → ∃ k, k ≤ n ∧ reg c n = held shape k)
    (hspread : ∀ c n, support c ≤ n → held shape n ⊆ reg c n) :
    LocalizationByBoundary shape none support reg := by
 intro c n
 by_cases hs : support c ≤ n
 · obtain ⟨k, hk, he⟩ := hrule c n hs
   have h1 : reg c n ⊆ held shape n := by rw [he]; exact held_monotone shape hk
   simp only [geometricRegion, hs, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
   exact Finset.Subset.antisymm h1 (hspread c n hs)
 · simp only [geometricRegion, hs, ↓reduceIte]
   exact hpre c n hs


theorem region_is_held {C : Type*} {shape : Shape} {boundary : Option ClosedSurface}
 {support : C → Tier} {reg : C → Tier → Finset Event}
 (h : LocalizationByBoundary shape boundary support reg) (c : C) (n : Tier) : reg c n⊆held shape n := by
 rw [h c n]
 by_cases hs : support c≤n
 · cases hb : boundary.isSome
   · simp [geometricRegion,hs,hb]
   · simpa [geometricRegion,hs,hb] using held_monotone shape hs
 · simp [geometricRegion,hs]

theorem localized_card {C : Type*} {shape : Shape} {boundary : Option ClosedSurface}
 {support : C → Tier} {reg : C → Tier → Finset Event}
 (h : LocalizationByBoundary shape boundary support reg) (hb : boundary.isSome=true) (c : C) (n : Tier) :
 (reg c n).card=if support c≤n then coneCount shape (support c) else 0 := by
 rw [h c n]
 by_cases hs : support c≤n
 · simpa [geometricRegion,hs,hb] using held_card shape (support c)
 · simp [geometricRegion,hs]

theorem delocalized_card {C : Type*} {shape : Shape} {support : C → Tier}
 {reg : C → Tier → Finset Event}
 (h : LocalizationByBoundary shape none support reg) (hzero : ∀ c,support c=0) (c : C) (n : Tier) :
 (reg c n).card=coneCount shape n := by
 rw [h c n]
 have hs : support c≤n := by rw [hzero c]; exact Fin.zero_le _
 simpa [geometricRegion,hs] using held_card shape n

theorem held_nonempty (shape : Shape) (n : Tier) : (held shape n).Nonempty := by
 have hs := held_monotone shape (Fin.zero_le n)
 exact ⟨origin,hs (by simp [held,heldAt])⟩

theorem region_nonempty_iff {C : Type*} {shape : Shape} {boundary : Option ClosedSurface}
 {support : C → Tier} {reg : C → Tier → Finset Event}
 (h : LocalizationByBoundary shape boundary support reg) (c : C) (n : Tier) :
 (reg c n).Nonempty ↔ support c≤n := by
 rw [h c n]
 by_cases hs : support c≤n
 · cases hb : boundary.isSome
   · simpa [geometricRegion,hs,hb] using held_nonempty shape n
   · simpa [geometricRegion,hs,hb] using held_nonempty shape (support c)
 · simp [geometricRegion,hs]

def leptonSupport (c : Coordinate) : Tier :=
 ⟨geometricDimension (kind c),by cases kind c <;> decide +kernel⟩

theorem lepton_support_count (shape : Shape) (c : Coordinate) :
 coneCount shape (leptonSupport c)=if kind c=.count ∨ kind c=.channel then 1 else
   if kind c=.configuration then Delta else Delta^2 := by
 have hc := cone_counts shape
 cases he : kind c
 · simpa [leptonSupport,he,geometricDimension] using hc.1
 · simpa [leptonSupport,he,geometricDimension] using hc.1
 · simpa [leptonSupport,he,geometricDimension] using hc.2.1
 · simpa [leptonSupport,he,geometricDimension] using hc.2.2

theorem lepton_reg_count {shape : Shape} {boundary : Option ClosedSurface}
 {reg : Coordinate → Tier → Finset Event}
 (h : LocalizationByBoundary shape boundary leptonSupport reg) (hb : boundary.isSome=true)
 (c : Coordinate) (n : Tier) :
 (reg c n).card=if leptonSupport c≤n then
   (if kind c=.count ∨ kind c=.channel then 1 else if kind c=.configuration then Delta else Delta^2) else 0 := by
 rw [localized_card h hb,lepton_support_count]

end PMFermionConstants.Localization
