import PMFermionConstants.RegulationForcing

/-!
# Termination, retained records, colour counts and the A slot

The forcing theorem fixes fresh regulation. Raw records can retain previously
paid coordinates, so raw equality with earliest is false. The Economy contract
prices actual new event instances. An empty fresh
coordinate set implies zero coordinate-ADMISSION price only; it does not
imply zero periodic regulation over an expanding region. A physical claim that
the only remaining branch is saturation also needs the two-branch placement
admission; the theorem below states exactly the existing model scope.

For colour, unequal clock maps alone do not prove zero time subtraction.
Removing a boundary term and subtracting no parent time gives D by the named
configuration reading. A fully displaceable unanchored D-coordinate frame
needs D regulated coordinates, but if they are all regulated at tier zero,
NESTED fresh counts are D,0,0,..., not D at every tier. A per-tier D law must
mean total regulation, or use distinct tier-indexed records/identities. The
missing physical frame, readout and reset/execution map is not supplied here.
-/
noncomputable section
namespace PMFermionConstants.RegulationForcing
open PMElementaryParticles
open Finset PMSubstrate PMSubstrate.E8Values SupportDimension
open SectorCurrency PMConstants.RegulatoryLabels

theorem coordinate_inventory : Fintype.card Label=nu+sigma+chi ∧
 Fintype.card Coordinate=1+Fintype.card Label := by
 constructor
 · simpa only [nu_eq,sigma_eq,chi_eq] using label_count.1
 · simp only [Coordinate,Fintype.card_sum,Fintype.card_unit]

/-- An explicit canonical model exists; the forcing theorem is nonvacuous. -/
theorem earliest_persists : TierPersistence channels earliest (eligible geometricDimension id) := by
 intro n
 apply (restores_iff_coverage _ _).2
 intro c hc
 have hn : geometricDimension (kind c)≤n := by simpa [eligible] using hc
 by_cases hp : c∈channels
 · exact mem_union_left _ (mem_union_left _ hp)
 · have he : c∈earliest (geometricDimension (kind c)) := by
     rw [←dimension_layer]
     simp [hp]
   by_cases heq : geometricDimension (kind c)=n
   · rw [heq] at he
     exact mem_union_right _ he
   · have hlt : geometricDimension (kind c)<n := by omega
     exact mem_union_left _ (mem_union_right _ (mem_biUnion.2 ⟨_,mem_range.2 hlt,he⟩))

theorem full_admission : SupportedDisplaceable geometricDimension id (eligible geometricDimension id) :=
 fun _ => subset_rfl

/-- Retain every eligible non-parent coordinate, including already paid ones. -/
def retained : Increment := fun n => eligible geometricDimension id n\channels

theorem retained_support : SupportRule geometricDimension id testSurface retained := by
 intro n c hc
 have hm := (mem_sdiff.1 hc).1
 have hdim : geometricDimension (kind c)≤n := by simpa [eligible] using hm
 refine ⟨hdim,?_⟩
 intro hb
 have hn : 2≤n := by simpa [hb,geometricDimension] using hdim
 simp [testSurface,hn]

theorem retained_persists : TierPersistence channels retained (eligible geometricDimension id) := by
 intro n
 apply (restores_iff_coverage _ _).2
 intro c hc
 by_cases hp : c∈channels
 · exact mem_union_left _ (mem_union_left _ hp)
 · exact mem_union_right _ (mem_sdiff.2 ⟨hc,hp⟩)

theorem raw_equality_not_forced :
 SupportRule geometricDimension id testSurface retained ∧
 SupportedDisplaceable geometricDimension id (eligible geometricDimension id) ∧
 TierPersistence channels retained (eligible geometricDimension id) ∧ retained≠earliest := by
 refine ⟨retained_support,full_admission,retained_persists,?_⟩
 intro he
 have hm : Sum.inl ()∈retained 1 := by decide +kernel
 have hn : Sum.inl ()∉earliest 1 := by decide +kernel
 rw [he] at hm
 exact hn hm

/-- [Named Economy pricing premise] An empty set of new executed events is
not priced. Coordinate admission is one specialization; periodic regulation
uses coordinate-site instances, not merely newly introduced names. -/
def EconomyUnpricedEmpty {Event : Type*} (newEvents : ℕ → Finset Event) (price : ℕ → ℝ) : Prop :=
 ∀ n,newEvents n=∅ → price n=0

section Forced
variable {dim : Invariant → ℕ} {held : ℕ → ℕ}
 {surface : ℕ → Option PMSubstrate.ImpedanceTerms.ClosedSurface} {increment admitted : Increment}
 (ht : SupportTyping dim) (hd : ConeDimensionIdentification held) (hs : SupportRule dim held surface increment)
 (ha : SupportedDisplaceable dim held admitted) (hp : TierPersistence channels increment admitted)
include ht hd hs ha hp

theorem regulation_terminated {n : ℕ} (hn : 3≤n) : fresh channels increment n=∅ := by
 rw [fresh_eq_earliest ht hd hs ha hp]
 simp [earliest,show n≠0 by omega,show n≠1 by omega,show n≠2 by omega]

theorem all_nonparent_in_history {n : ℕ} (hn : 3≤n) {c : Coordinate} (hc : c∉channels) :
 c∈history increment n := by
 have hb : geometricDimension (kind c)≤2 := by cases kind c <;> norm_num [geometricDimension]
 have he : c∈fresh channels increment (geometricDimension (kind c)) := by
   rw [fresh_eq_earliest ht hd hs ha hp,←dimension_layer]
   simp [hc]
 exact mem_biUnion.2 ⟨_,mem_range.2 (by omega),(mem_sdiff.1 he).1⟩

/-- No later coordinate-ADMISSION charge. This does not rule out new
regulation events on already-known coordinates or an enlarged held region. -/
theorem no_paid_late_coordinate_admission {price : ℕ → ℝ}
 (he : EconomyUnpricedEmpty (fun n => fresh channels increment n) price)
 {n : ℕ} (hn : 3≤n) : price n=0 := he n (regulation_terminated ht hd hs ha hp hn)
end Forced

/-- Within LeadingSlots' explicit TWO-BRANCH model a positive leading charge
with zero held bill must use its saturated branch. This is not a proof that
all physical sectors are exhausted by that model or that zero reserve holds. -/
theorem within_model_only_saturation (placement : LeadingSlots.CapacityPlacement)
 (a : SourcedEntry) (B : ℝ) (hB : 0≤B) (other : Subsystem → Pillar → SourcedEntry)
 (hz : a.events.net=0)
 (hpaid : 0<(LeadingSlots.fillLeading placement a B hB other .A .capacity).events.net+
   (LeadingSlots.fillLeading placement a B hB other .C .capacity).events.net) :
 placement=.saturatedInterface ∧
 LeadingSlots.BudgetLevel
  ((LeadingSlots.fillLeading placement a B hB other .A .capacity).events.net+
   (LeadingSlots.fillLeading placement a B hB other .C .capacity).events.net) B := by
 cases placement
 · have hv := (LeadingSlots.filled_leading_values a B hB other).1
   have hx := congrArg (fun p : ℝ × ℝ => p.1+p.2) hv
   simp only [hz,add_zero] at hx
   linarith
 · refine ⟨rfl,?_⟩
   have hv := (LeadingSlots.filled_leading_values a B hB other).2
   simpa [LeadingSlots.BudgetLevel] using congrArg (fun p : ℝ × ℝ => p.1+p.2) hv

/-- Distinct clocks are not, by themselves, a dimension-pricing contract. -/
def OwnCadence (sectorClock parentClock : ℕ → ℕ) : Prop :=
 ¬ParentClockIdentification sectorClock parentClock

/-- Named configuration admission: use configDim with no own-boundary term.
The zero time subtraction must be admitted separately; clock inequality
alone does not identify it. Existing isolation ownership links stay required. -/
def ColourConfigurationIdentification (count subtractedTime : ℕ)
 (boundary : Option PMSubstrate.ImpedanceTerms.ClosedSurface) : Prop :=
 count=(Derived.configDim D subtractedTime-2)+(if boundary.isSome then 2 else 0)

theorem colour_configuration_D {count subtractedTime : ℕ}
 {boundary : Option PMSubstrate.ImpedanceTerms.ClosedSurface}
 (h : ColourConfigurationIdentification count subtractedTime boundary)
 (hb : boundary=none) (ht : subtractedTime=0) : count=D := by
 simpa [ColourConfigurationIdentification,Derived.configDim,hb,ht] using h

theorem confined_colour_configuration {count subtractedTime : ℕ}
 {isolated : Catalogue.Object → Prop}
 {boundary : Catalogue.Object → Option PMSubstrate.ImpedanceTerms.ClosedSurface}
 (hc : Catalogue.IsolatedColourPremise isolated)
 (ho : SupportIsolation.BoundaryOwnershipIdentification isolated boundary)
 {o : Catalogue.Object} (hcol : ¬Catalogue.colourSinglet o)
 (hcfg : ColourConfigurationIdentification count subtractedTime (boundary o)) (ht : subtractedTime=0) : count=D :=
 colour_configuration_D hcfg (SupportIsolation.colour_no_owned_boundary hc ho hcol) ht

/-- [Named frame identification] No direction is supplied by the parent.
This does not yet construct the physical independent-axis readout. -/
def UnanchoredColourFrame (parent : Finset (Fin D)) : Prop := parent=∅

theorem own_cadence_not_zero_subtraction :
 OwnCadence (fun n => 2*n) id ∧ Derived.configDim D 1-2=D-1 ∧ Derived.configDim D 1-2≠D := by
 refine ⟨?_,by simp [Derived.configDim],?_⟩
 · intro h
   have he := congrFun h 1
   norm_num at he
 · norm_num [Derived.configDim,D_eq]

/-- A supplied fully regulated unanchored D-axis frame has D TOTAL labels.
Its physical frame/readout and all-axis displacement admission are not
consequences of RM or of clock inequality. -/
theorem colour_total_count (regulated : ℕ → Finset (Fin D))
 (h : ∀ n,(univ : Finset (Fin D))⊆regulated n) (n : ℕ) : (regulated n).card=D := by
 have he : regulated n=univ := eq_univ_of_forall (fun x => h n (mem_univ x))
 rw [he,card_univ,Fintype.card_fin]

theorem unanchored_colour_count {parent regulated : Finset (Fin D)}
 (hp : UnanchoredColourFrame parent) (hc : (univ : Finset (Fin D))⊆parent∪regulated) : regulated.card=D := by
 change parent=∅ at hp
 have hr : (univ : Finset (Fin D))⊆regulated := by rw [hp,empty_union] at hc; exact hc
 have he : regulated=univ := eq_univ_of_forall (fun x => hr (mem_univ x))
 rw [he,card_univ,Fintype.card_fin]

/-- If all D identities are regulated at zero, later NESTED fresh sets are
empty. Constant per-tier D requires a different ownership/reset/identity law. -/
theorem colour_fresh_not_constant (record : ℕ → Finset (Fin D)) (h0 : record 0=univ) :
 (record 0\(range 0).biUnion record).card=D ∧
 ∀ n,0<n → (record n\(range n).biUnion record).card=0 := by
 constructor
 · simp only [range_zero,biUnion_empty,sdiff_empty,h0,card_univ,Fintype.card_fin]
 · intro n hn
   apply card_eq_zero.2
   apply sdiff_eq_empty_iff_subset.2
   intro c hc
   exact mem_biUnion.2 ⟨0,mem_range.2 hn,by rw [h0]; exact mem_univ c⟩

theorem colour_constant_fresh_impossible (record : ℕ → Finset (Fin D)) (h0 : record 0=univ) :
 ¬∀ n,(record n\(range n).biUnion record).card=D := by
 intro h
 have hz := (colour_fresh_not_constant record h0).2 1 (by norm_num)
 have he := h 1
 rw [hz] at he
 norm_num [D_eq] at he

theorem grid_consistency : RM=D*Delta := by norm_num [RM_eq,D_eq,Delta_eq]

/-- Fresh-label ADMISSION consumes the forced count through the earlier event
source. This does not price recurring regulation across an enlarged region;
Localization.localized_A_value supplies that separate execution reading. -/
theorem forced_fresh_admission_slot {dim : Invariant → ℕ} {held : ℕ → ℕ}
 {surface : ℕ → Option PMSubstrate.ImpedanceTerms.ClosedSurface} {increment admitted : Increment}
 (ht : SupportTyping dim) (hd : ConeDimensionIdentification held) (hs : SupportRule dim held surface increment)
 (ha : SupportedDisplaceable dim held admitted) (hp : TierPersistence channels increment admitted)
 (n heldEvents : ℕ) (B : ℝ) (hB : 0≤B) (other : Subsystem → Pillar → SourcedEntry) :
 (SupportIsolation.fillA channels increment n heldEvents B hB other .A .capacity).events.net=
 ((earliest n).card:ℝ)*(heldEvents:ℝ) := by
 rw [SupportIsolation.A_slot_value,k,fresh_eq_earliest ht hd hs ha hp]

end PMFermionConstants.RegulationForcing
