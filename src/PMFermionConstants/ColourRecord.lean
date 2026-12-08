import PMFermionConstants.SectorMap
import PMFermionConstants.SectorMargin
import PMElementaryParticles.RecordEncoding
import PMConstants.AvailabilityAudit
import PersistenceMechanics.Rates
/-!
# Subsystem B: the colour record's reference cell and payload

The colour record keeps one reference value in its own `D x Delta` grid. Economy places exactly
one reference cell (`reference_cell_selected`), so the payload fraction is `overhead = 171/172`
(`grid_card`, `payload_count`, `payload_fraction`); under the four-row availability mixture the
dynamic value is the same (`four_row_mixture`). `reserved`, `payload`: the B reservation for a record
with or without colour. `mapEntry`, `ledger`: B's Map entry on A's baseline.
-/
noncomputable section
namespace PMFermionConstants.ColourRecord
open PMElementaryParticles
open Finset PersistenceMechanics PMSubstrate PMSubstrate.E8Values
open PMConstants.PacketGaugeActions HeavyFlipControl
open PMConstants.General.ReferenceCapacity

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

theorem grid_card : Fintype.card Grid=RM := by simp [Grid,RM_eq,Delta_eq]

theorem payload_count (cell : Grid) : Fintype.card {c : Grid // c≠cell}=RM-1 := by
 simpa only [RM_eq] using PMConstants.AvailabilityAudit.card_others cell

theorem payload_fraction (cell : Grid) :
 (Fintype.card {c : Grid // c≠cell}:ℝ)/(Fintype.card Grid:ℝ)=overhead := by
 rw [payload_count,grid_card]
 rfl

/-- Dynamic availability is this value under the existing FOUR-ROW mixture. -/
theorem four_row_mixture (t : Fin Delta) (cell : Grid) :
 (∑ d : Fin 4,(1-PMConstants.AvailabilityAudit.hits (d,t) cell/(Delta:ℝ)))/(D:ℝ)=overhead := by
 simpa [Delta_eq,D_eq,overhead_eq] using PMConstants.AvailabilityAudit.direction_average t cell

/-- [Named B-only reservation policy] No colour distinction means no B colour
cell; this makes no statement about references for A, C or other metadata.
The retained flag is NOT selected by comparing decay and refresh rates. -/
def reserved (hasColour retained : Bool) (cell : Grid) : Finset Grid :=
 if hasColour && retained then {cell} else ∅

def payload (hasColour retained : Bool) (cell : Grid) : ℝ :=
 ((univ\reserved hasColour retained cell).card:ℝ)/(Fintype.card Grid:ℝ)

/-- B Map provision is reference maintenance minus actual parent sharing.
The lost-register fraction is not itself a price in the phase-event currency. -/
def mapEntry (c : SectorMap.ReferenceCost Grid) (refs parent : Finset Grid) : LedgerSigns.Entry :=
 ⟨c.value refs,c.value (refs∩parent),c.nonneg _,c.nonneg _⟩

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

end PMFermionConstants.ColourRecord
