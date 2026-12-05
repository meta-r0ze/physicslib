import PMFermionConstants.SectorMap
import PMFermionConstants.SectorMargin
import PMElementaryParticles.RecordEncoding
import PMConstants.AvailabilityAudit
import PersistenceMechanics.Rates

/-!
# Subsystem B: the colour record (Nested Rule 2)

Subsystem A is the generation ladder; C is the still-open mass interface.
Here lepton record fibres contain TWO states but no colour distinction;
colour fibres contain 2*3 states. Thus colour metadata needs at least three
states, and full channel reversibility still needs six. A reference VALUE
is additionally retained in a reference-relative colour-axis field chart.
Three colour labels and one retained reference are different resources, not
a theorem that the combined alphabet has four states or costs four events.

ReferenceCellIdentification names the existing colourSymmetric internal-axis
state at one D*Delta grid cell. Neither those axes nor the finite fibre count
select this grid placement, a physical word width or a one-cell reservation.
With that allocation, the register-count payload fraction is overhead. Its
use as time availability additionally needs the four-row mixture; a single
trajectory has a different fraction (AvailabilityAudit). A known fixed
reference alone can cost no full-width slot in the existing static model.

Rates do NOT give the proposed binary lifetime switch. For Gamma,r>0,
survival at one refresh is strictly between zero and one on BOTH sides of
Gamma=r. Comparing 1/Gamma with 1/r compares a mean life with a period, not
an individual survival time or a reference-need theorem. Even a short-lived
absolute record needs reference information while it exists. The retained
booking flag therefore stays a named storage/readout input. A uniform,
pay-only-when-alive expected-payload model gives a smooth intermediate
fraction, not a hard cutoff. No rate or policy is selected here.

Rule 2 supplies a metadata floor, not W or R. SectorMargin/MinimumMargin
supplies the additional robust correction model and positive price/clock
contract; W and R remain symbolic. mapTerm and marginTerm are existing
vacuum scalars, not a colour disturbance or viable-radius specification.

The partial ledger reuses A's SAME baseline and symbolic Capacity provision,
then adds B's fresh reference maintenance (provision minus actual parent
sharing) and its admitted correction provision. A reserved fraction is not
a phase-event price: ReferenceCost and correction pricing are named inputs.
No particle ledger amount, measurement or interface price is used.
-/
noncomputable section
namespace PMFermionConstants.ColourRecord
open PMElementaryParticles
open Finset PersistenceMechanics PMSubstrate PMSubstrate.E8Values
open PMConstants.PacketGaugeActions HeavyFlipControl
open PMConstants.General.ReferenceCapacity

/-- Only the colour coordinate; other distinctions in a fibre are not removed. -/
def colourLabel : Channels → Option (Fin 3)
 | .inl (a,_) | .inr (.inl (a,_)) => some a
 | .inr (.inr _) => none

theorem colour_flag_table : ∀ c : Channels,(colourLabel c).isSome= !(labelRecord c).1 := by
 decide +kernel

theorem fibre_counts (sign : Bool) :
 (univ.filter fun c : Channels => labelRecord c=(false,sign)).card=2*3 ∧
 (univ.filter fun c : Channels => labelRecord c=(true,sign)).card=2 := by
 cases sign
 · exact ⟨RecordEncoding.record_fibers.1,RecordEncoding.record_fibers.2.2.2⟩
 · exact ⟨RecordEncoding.record_fibers.2.1,RecordEncoding.record_fibers.2.2.1⟩

/-- A lepton record can decode its colour coordinate with Unit metadata.
This does not make its full two-state fibre reversible. -/
theorem lepton_no_colour_metadata : ∃ decode : Unit → Option (Fin 3),
 ∀ c : Channels, (labelRecord c).1=true → decode ()=colourLabel c := by
 refine ⟨fun _ => none,?_⟩
 decide +kernel

theorem lepton_still_needs_metadata {M : Type*} [Fintype M] (metadata : Channels → M)
 (hi : Function.Injective (ReversibleEncoding.encode labelRecord metadata)) : 2≤Fintype.card M := by
 have h := ReversibleEncoding.fiber_card_le labelRecord metadata hi (true,true)
 rw [RecordEncoding.record_fibers.2.2.1] at h
 exact h

/-- At least three colour states; full metadata actually needs six states. -/
theorem colour_metadata_floor {M : Type*} [Fintype M] (metadata : Channels → M)
 (hi : Function.Injective (ReversibleEncoding.encode labelRecord metadata)) :
 3≤Fintype.card M ∧ 6≤Fintype.card M := by
 have h := RecordEncoding.metadata_lower_bound M metadata hi
 exact ⟨by omega,h⟩

/-- Each signed colour record really has all three colour labels. -/
theorem colour_labels_present : ∀ sign : Bool, ∀ a : Fin 3, ∃ c : Channels,
 labelRecord c=(false,sign) ∧ colourLabel c=some a := by
 decide +kernel

/-- Even when only colour (not full channel identity) must be decoded,
three metadata states are necessary for a signed colour record. -/
theorem colour_decoder_floor {M : Type*} [Fintype M] (sign : Bool)
 (metadata : Channels → M) (decode : M → Option (Fin 3))
 (read : ∀ c,labelRecord c=(false,sign) → decode (metadata c)=colourLabel c) :
 3≤Fintype.card M := by
 let representative (a : Fin 3) := Classical.choose (colour_labels_present sign a)
 have hc (a : Fin 3) : labelRecord (representative a)=(false,sign) ∧
     colourLabel (representative a)=some a := Classical.choose_spec (colour_labels_present sign a)
 have hi : Function.Injective (fun a => metadata (representative a)) := by
   intro a b hab
   have he := congrArg decode hab
   rw [read _ (hc a).1,read _ (hc b).1,(hc a).2,(hc b).2] at he
   exact Option.some.inj he
 simpa using Fintype.card_le_of_injective _ hi

/-- Three colour-axis values are reference plus TWO nonself differences.
This chart preserves state count; no reference cell follows from it. -/
theorem colour_axis_reference_chart {A : Type*} [AddGroup A] [Fintype A] :
 Fintype.card (Fin 3 → A)=Fintype.card A*(Fintype.card A)^2 := by
 have h := Fintype.card_congr (ReversibleEncoding.relativeEquiv (A := A) (0 : Fin 3))
 have hc : Fintype.card {i : Fin 3 // i≠0}=2 := by decide +kernel
 simpa [Fintype.card_prod,Fintype.card_fun,hc] using h

theorem colour_axes_need_reference {A : Type*} [AddGroup A] [Nontrivial A] :
 ¬Function.Injective (fun x : Fin 3 → A => fun i : {i : Fin 3 // i≠0} => x i-x 0) :=
 ReversibleEncoding.differences_without_reference_not_injective 0

/-- Internal colour reference data are stored at this phase-grid cell. That one
cell is reserved is `reference_cell_selected`; existence and preparation are inputs. -/
def ReferenceCellIdentification (cell : Grid) (record : Grid → RecordEncoding.Axes) : Prop :=
 record cell=RecordEncoding.colourSymmetric

/-- **Economy places one reference cell.** If at least one in-band reference cell is
required and the layout maximizes payload (Economy; the same selection that fixes eta
upstream, `PMConstants.ReferenceFrames.optimal_172_overhead`), exactly one cell is
reserved. The reference is in-band because no parent supplies the colour frame. -/
theorem reference_cell_selected (R : Finset Grid) (hR : R.Nonempty)
 (hopt : ∀ S : Finset Grid,S.Nonempty → (Finset.univ\S).card≤(Finset.univ\R).card) :
 R.card=1 := by
 obtain ⟨c,hc⟩ := hR
 have h := hopt {c} ⟨c,Finset.mem_singleton_self c⟩
 rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_sdiff_of_subset (Finset.subset_univ _),
   Finset.card_singleton] at h
 have hpos : 0<R.card := Finset.card_pos.2 ⟨c,hc⟩
 have hle : R.card≤(Finset.univ : Finset Grid).card := Finset.card_le_card (Finset.subset_univ R)
 omega

theorem reference_is_colour : RecordEncoding.colourSymmetric 0=0 ∧
 ∀ j : Fin 4,j≠0 → 0<RecordEncoding.colourSymmetric j :=
 ⟨RecordEncoding.colourSymmetric_lepton_axis,RecordEncoding.colourSymmetric_positive⟩

theorem grid_card : Fintype.card Grid=RM := by simp [Grid,RM_eq,Delta_eq]

theorem payload_count (cell : Grid) : Fintype.card {c : Grid // c≠cell}=RM-1 := by
 simpa only [RM_eq] using PMConstants.AvailabilityAudit.card_others cell

/-- Reuse the existing place equivalence, not a second grid encoding. -/
theorem place_enumerates (cell : Grid) : Nonempty ({c : Grid // c≠cell} ≃ Fin (RM-1)) := by
 simpa only [RM_eq] using ⟨PMConstants.AvailabilityAudit.place cell⟩

theorem payload_fraction (cell : Grid) :
 (Fintype.card {c : Grid // c≠cell}:ℝ)/(Fintype.card Grid:ℝ)=overhead := by
 rw [payload_count,grid_card]
 rfl

/-- Dynamic availability is this value under the existing FOUR-ROW mixture. -/
theorem four_row_mixture (t : Fin Delta) (cell : Grid) :
 (∑ d : Fin 4,(1-PMConstants.AvailabilityAudit.hits (d,t) cell/(Delta:ℝ)))/(D:ℝ)=overhead := by
 simpa [Delta_eq,D_eq,overhead_eq] using PMConstants.AvailabilityAudit.direction_average t cell

theorem one_trajectory_is_not_overhead (origin cell : Grid) :
 1-PMConstants.AvailabilityAudit.hits origin cell/(Delta:ℝ)≠overhead := by
 simpa [Delta_eq,overhead_eq] using PMConstants.AvailabilityAudit.trajectory_ne origin cell

/-- A fixed known reference alone does not force a full-width slot loss. -/
theorem fixed_reference_need_not_reserve (alphabet : ℕ) : Encodable RM RM alphabet 1 :=
 canonical_reference_no_payload_loss RM alphabet

/-- If the origin address is independent and words are ternary, ONE slot is
not enough. This is a specific width/address model, not a colour-field theorem. -/
theorem ternary_origin_not_one_slot : ¬Encodable RM (RM-1) 3 RM := by
 intro h
 have hb := ternary_payload_bound (RM-1) h
 norm_num [RM_eq] at hb

/-- [Named B-only reservation policy] No colour distinction means no B colour
cell; this makes no statement about references for A, C or other metadata.
The retained flag is NOT selected by comparing decay and refresh rates. -/
def reserved (hasColour retained : Bool) (cell : Grid) : Finset Grid :=
 if hasColour && retained then {cell} else ∅

def payload (hasColour retained : Bool) (cell : Grid) : ℝ :=
 ((univ\reserved hasColour retained cell).card:ℝ)/(Fintype.card Grid:ℝ)

theorem retained_payload (cell : Grid) : payload true true cell=overhead := by
 simp only [payload,reserved,Bool.true_and,ite_true,sdiff_singleton_eq_erase]
 rw [card_erase_of_mem (mem_univ cell),card_univ,grid_card]
 exact_mod_cast (rfl : overhead=((RM-1:ℕ):ℝ)/(RM:ℝ))

theorem no_colour_cell (retained : Bool) (cell : Grid) :
 reserved false retained cell=∅ ∧ payload false retained cell=1 := by
 simp [reserved,payload,Grid]

theorem lepton_record_no_cell (channel : Channels) (hl : (labelRecord channel).1=true)
 (retained : Bool) (cell : Grid) :
 reserved (colourLabel channel).isSome retained cell=∅ ∧
 payload (colourLabel channel).isSome retained cell=1 := by
 rw [colour_flag_table,hl]
 exact no_colour_cell retained cell

theorem no_retained_booking (cell : Grid) :
 reserved true false cell=∅ ∧ payload true false cell=1 := by
 simp [reserved,payload,Grid]

/-- Rate comparisons concern MEAN life, not hard bounds on individual lifetimes. -/
theorem mean_life_comparison (Gamma r : ℝ) (hG : 0<Gamma) (hr : 0<r) :
 (r<Gamma → Rates.meanLife Gamma hG<1/r) ∧
 (Gamma<r → 1/r<Rates.meanLife Gamma hG) := by
 constructor
 · intro h; exact one_div_lt_one_div_of_lt hr h
 · intro h; exact one_div_lt_one_div_of_lt hG h

/-- Both faster and slower positive decay rates have survivors AND losses at
the first refresh. Neither proposed deterministic rate implication follows. -/
theorem survival_not_binary (Gamma r : ℝ) (hG : 0<Gamma) (hr : 0<r) :
 0<Rates.survive Gamma (1/r) ∧ Rates.survive Gamma (1/r)<1 := by
 refine ⟨Rates.positive _ _,?_⟩
 rw [Rates.survive_eq,Real.exp_lt_one_iff]
 have ht : 0<1/r := one_div_pos.2 hr
 nlinarith

/-- Short mean life does not remove the instantaneous Rule 2 information
requirement for an unrestricted nontrivial absolute colour-axis field. -/
theorem short_life_record_still_lossy {A : Type*} [AddGroup A] [Nontrivial A]
 (Gamma r : ℝ) (hr : 0<r) (hfast : r<Gamma) :
 Rates.meanLife Gamma (hr.trans hfast)<1/r ∧
 ¬Function.Injective (fun x : Fin 3 → A => fun i : {i : Fin 3 // i≠0} => x i-x 0) :=
 ⟨(mean_life_comparison Gamma r (hr.trans hfast) hr).1 hfast,colour_axes_need_reference⟩

/-- Optional pricing/availability model: a cell is reserved iff alive at the
first refresh, with UNIFORM cell weight. Not a physical retention theorem. -/
def expectedPayload (Gamma r : ℝ) : ℝ := 1-Rates.survive Gamma (1/r)/(RM:ℝ)

theorem expected_payload_intermediate (Gamma r : ℝ) (hG : 0<Gamma) (hr : 0<r) :
 overhead<expectedPayload Gamma r ∧ expectedPayload Gamma r<1 := by
 have hs := survival_not_binary Gamma r hG hr
 norm_num [expectedPayload,overhead_eq,RM_eq] at *
 constructor <;> linarith

/-- Counterexample to a zero expected reservation above the refresh rate,
under the explicitly stated uniform pay-when-alive model. -/
theorem fast_rate_counterexample (Gamma r : ℝ) (hr : 0<r) (hfast : r<Gamma) :
 0<Rates.survive Gamma (1/r) ∧ expectedPayload Gamma r≠1 :=
 ⟨Rates.positive _ _,ne_of_lt (expected_payload_intermediate Gamma r (hr.trans hfast) hr).2⟩

/-- Slow positive decay still does not guarantee a full retained cell for
every realization; the expected factor differs from static overhead. -/
theorem slow_rate_counterexample (Gamma r : ℝ) (hG : 0<Gamma) (hslow : Gamma<r) :
 Rates.survive Gamma (1/r)<1 ∧ expectedPayload Gamma r≠overhead :=
 ⟨(survival_not_binary Gamma r hG (hG.trans hslow)).2,
 ne_of_gt (expected_payload_intermediate Gamma r hG (hG.trans hslow)).1⟩

/-- Retained colour remainder floor; the mechanism does not set its count,
noise W, radius R, gain-as-rate price, clock or correlations. -/
theorem remainder_floor {Q M : Type*} [Fintype M] (remainders : ℕ) (q : Q)
 (metadata : Q × Fin remainders → M)
 (hi : Function.Injective (ReversibleEncoding.encode Prod.fst metadata)) :
 remainders≤Fintype.card M := SectorMargin.record_floor remainders q metadata hi

theorem colour_margin (W R price : ℝ) (hW : 0<W) (hWR : W≤R) (hp : 0<price) :
 MinimumMargin.Admissible W R (W/R) ∧ MinimumMargin.Minimizes W R price (W/R) :=
 SectorMargin.cheapest_record W R price hW hWR hp

/-- B Map provision is reference maintenance minus actual parent sharing.
The lost-register fraction is not itself a price in the phase-event currency. -/
def mapEntry (c : SectorMap.ReferenceCost Grid) (refs parent : Finset Grid) : LedgerSigns.Entry :=
 ⟨c.value refs,c.value (refs∩parent),c.nonneg _,c.nonneg _⟩

theorem map_is_fresh (c : SectorMap.ReferenceCost Grid) (refs parent : Finset Grid) :
 (mapEntry c refs parent).net=c.value (refs\parent) := by
 change c.value refs-c.value (refs∩parent)=c.value (refs\parent)
 rw [c.fresh_cost refs parent]
 ring

/-- Separate the reference provision from SectorMap's existing sharing credit. -/
theorem map_provision_and_sharing (c : SectorMap.ReferenceCost Grid) (refs parent : Finset Grid) :
 (mapEntry c refs parent).net=c.value refs+(c.mapEntry refs parent).net := by
 simp [mapEntry,SectorMap.ReferenceCost.mapEntry,LedgerSigns.Entry.net]
 ring

/-- Parent-maintained cell identity, not merely equal prices, removes the
sector's fresh maintenance bill for the active one-cell booking. -/
theorem shared_cell_no_map_charge (c : SectorMap.ReferenceCost Grid) (cell : Grid)
 (parent : Finset Grid) (h : cell∈parent) :
 (mapEntry c (reserved true true cell) parent).net=0 := by
 have hs : reserved true true cell⊆parent := by simpa [reserved] using singleton_subset_iff.2 h
 have he : reserved true true cell\parent=∅ := sdiff_eq_empty_iff_subset.2 hs
 rw [map_is_fresh,he,c.empty]

/-- Reuse A's exact baseline and symbolic Capacity provision; add only B's
reference and correction bill. Their physical ownership/price are named inputs. -/
def ledger (c : SectorMap.ReferenceCost Grid) (refs parent : Finset Grid)
 (name : String) (base capacity margin : ℝ) (hb : 0≤base) (hc : 0≤capacity) (hm : 0≤margin) :
 LedgerSigns.Ledger (Fin 3) where
 baselineName := name
 baseline := base
 baseline_nonneg := hb
 entry := ![SectorCapacity.provisionEntry capacity hc,mapEntry c refs parent,
   SectorCapacity.provisionEntry margin hm]

theorem ledger_value (c : SectorMap.ReferenceCost Grid) (refs parent : Finset Grid)
 (name : String) (base capacity margin : ℝ) (hb : 0≤base) (hc : 0≤capacity) (hm : 0≤margin) :
 (ledger c refs parent name base capacity margin hb hc hm).value=
 (SectorCapacity.capacityLedger name base capacity hb hc).value+c.value (refs\parent)+margin := by
 simp [ledger,LedgerSigns.Ledger.value,SectorCapacity.capacityLedger,mapEntry,
   SectorCapacity.provisionEntry,Fin.sum_univ_three]
 rw [c.fresh_cost refs parent]
 ring

/-- B's admitted optimal correction cost on the same partial baseline. -/
theorem corrected_ledger (c : SectorMap.ReferenceCost Grid) (refs parent : Finset Grid)
 (name : String) (base capacity tau price W R : ℝ) (hb : 0≤base) (hc : 0≤capacity)
 (ht : 0<tau) (hp : 0<price) (hW : 0<W) (hWR : W≤R) :
 (ledger c refs parent name base capacity (SectorMargin.refreshCost tau price W R)
   hb hc (SectorMargin.cost_positive ht hp hW (hW.trans_le hWR)).le).value=
 (SectorCapacity.capacityLedger name base capacity hb hc).value+c.value (refs\parent)+tau*price*W/R := by
 rw [ledger_value,SectorMargin.refresh_cost_eq]

/-- A lepton-only colour coordinate books no B reference-maintenance cost.
It may still require other metadata and other subsystems' references. -/
theorem no_colour_map_cost (c : SectorMap.ReferenceCost Grid) (retained : Bool) (cell : Grid)
 (parent : Finset Grid) : (mapEntry c (reserved false retained cell) parent).net=0 := by
 rw [map_is_fresh,(no_colour_cell retained cell).1,empty_sdiff,c.empty]

end PMFermionConstants.ColourRecord
