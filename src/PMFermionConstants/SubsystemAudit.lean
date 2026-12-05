import PMFermionConstants.Coefficients

/-!
# Tier Ladder system audit: conflicts, typed candidates, no new prices

Bottom's preserved v2 certificate is arithmetic for a supplied area provision,
not a derivation of that provision. It inherits the missing generation-cone
map and reopened isolated tier-two layer. The two remaining fresh A layers
support two ADMISSION levels; neither a theorem counting physical generations
nor a no-paid-execution theorem follows (TierTwoGap counterexample).

The four uses of two are different objects: configuration chart dimension,
defect Euler characteristic, orientation labels, and a spatial slice's S^0
ends. The last candidate is type-checked only. Its endpoint locations, actual
paid regulation region, physical admission and generation assignment remain
open; no tau or bottom term is defined. No new physical premise is asserted.
-/
noncomputable section
namespace PMFermionConstants.SubsystemAudit
open PMElementaryParticles
open Finset PMSubstrate PMSubstrate.E8Values SupportDimension CorrectionsII BoundaryCredits
open SectorCurrency

/-- Current applicability assessment, not a mutation of preserved v2 exports. -/
def rowStatus : BoundaryClosures.IncludedRow → Coefficients.Status
 | .tau | .bottom => .underived
 | .top => .open
 | _ => .namedPremise

theorem bottom_and_tau_underived : rowStatus .bottom=.underived ∧ rowStatus .tau=.underived := ⟨rfl,rfl⟩

theorem bottom_export_is_only_a_certificate :
 (∃ q,BoundaryConventionV2.tierLadderBoundsV2 .bottom=some q) ∧ rowStatus .bottom=.underived :=
 ⟨⟨_,rfl⟩,rfl⟩

theorem no_A_layer_after_one {n : ℕ} (hn : 2≤n) :
 fresh channels TierTwoGap.AIncrement n=∅ := by
 by_cases h2 : n=2
 · subst n; exact TierTwoGap.A_has_no_fresh_two
 · have hi : TierTwoGap.AIncrement n=∅ := by
     simp [TierTwoGap.AIncrement,earliest,show n≠0 by omega,show n≠1 by omega,h2]
   simp [fresh,hi]

theorem two_supported_admission_levels :
 ((range 3).filter fun n => (fresh channels TierTwoGap.AIncrement n).Nonempty)={0,1} := by decide +kernel

theorem zero_later_admission {price : ℕ → ℝ}
 (he : RegulationForcing.EconomyUnpricedEmpty (fun n => fresh channels TierTwoGap.AIncrement n) price)
 {n : ℕ} (hn : 2≤n) : price n=0 := he n (no_A_layer_after_one hn)

/-- A shared floor alone never selects its equality mass. -/
theorem cone_floor_not_equality (floor : ℝ) : ∃ mass, floor≤mass ∧ mass≠floor := by
 exact ⟨floor+1,by linarith,by linarith⟩

theorem bottom_floor_cannot_recreate_old_layer {layer : Finset Coordinate}
 (h : layer=earliest 2) (ownership : Disjoint layer boundaries) : False :=
 TierTwoGap.old_layer_cannot_be_disjoint_A h ownership

/-- The shared-cone predicate cannot choose the tier map or supply equality. -/
theorem floor_does_not_select_generation_tier (g : PMSubstrate.Generation) :
 Localization.GenerationSharesCone (fun _ : Unit => g) (fun _ => 0) (fun _ => 0) (fun _ _ => 0) ∧
 Localization.GenerationSharesCone (fun _ : Unit => g) (fun _ => 2) (fun _ => 0) (fun _ _ => 0) ∧
 (0 : Localization.Tier)≠2 := by
 simp [Localization.GenerationSharesCone]

/-- A saturated interface alone is compatible with different supplied labels. -/
theorem saturation_does_not_select_generation (B : ℝ) :
 (∃ label : Fin 3,label=0 ∧ LeadingSlots.BudgetLevel B B) ∧
 (∃ label : Fin 3,label=2 ∧ LeadingSlots.BudgetLevel B B) :=
 ⟨⟨0,rfl,rfl⟩,⟨2,rfl,rfl⟩⟩

/-- Configuration boundary wires and hop boundary units are separate labels. -/
def chartLabels : Finset Coordinate := boundaryWires.image (fun i => Sum.inr (Sum.inr (Sum.inl i)))

theorem chart_and_orientation_units_distinct :
 chartLabels.card=2 ∧ boundaries.card=2 ∧ Disjoint chartLabels boundaries ∧
 Disjoint configurations boundaries := by decide +kernel

/-- The existing sharing contract only requires configuration membership,
not attachment to the intended two boundary-chart wires. -/
def BoundaryChartAttachment (attach : Reference → Coordinate) : Prop := ∀ i,attach i∈chartLabels

def positionAttachment (i : Reference) : Coordinate :=
 .inr (.inr (.inl ⟨i.val,by have h := i.isLt; omega⟩))

theorem sharing_does_not_select_boundary_chart :
 ∃ required parent,BoundaryReferenceShared true positionAttachment required parent ∧
 ¬BoundaryChartAttachment positionAttachment := by
 have hinj : Function.Injective positionAttachment := by decide +kernel
 have hcfg : ∀ i,positionAttachment i∈configurations := by decide +kernel
 refine ⟨(fun n => Finset.univ.filter (fun i => positionAttachment i∈restored n)),univ,
   ⟨hinj,hcfg,rfl,fun _ => rfl⟩,?_⟩
 unfold BoundaryChartAttachment
 decide +kernel

theorem general_surface_twos_separate :
 (2:ℤ)≠PMSubstrate.ImpedanceTerms.ClosedSurface.euler (.orientable 1) ∧
 Real.pi*(PMSubstrate.ImpedanceTerms.ClosedSurface.euler (.orientable 2):ℝ)<0 := by
 constructor
 · decide +kernel
 · norm_num [PMSubstrate.ImpedanceTerms.ClosedSurface.euler]
   linarith [Real.pi_pos]

/-- A nondegenerate spatial interval has two distinct ends. Radius zero
has no S^0 boundary in this candidate; it is not an activation or price law. -/
def sliceEnds (radius : ℕ) : Finset ℤ := if radius=0 then ∅ else {-(radius:ℤ),(radius:ℤ)}

theorem no_spatial_extent : sliceEnds 0=∅ := by simp [sliceEnds]

theorem slice_two_ends {r : ℕ} (hr : 0<r) : (sliceEnds r).card=2 := by
 have hp : (0:ℤ)<r := by exact_mod_cast hr
 have hne : -(r:ℤ)≠r := by omega
 simp [sliceEnds,show r≠0 by omega,hne]

/-- Euler characteristic of a finite zero-dimensional complex: all cells
are vertices. This is S^0's two-point model, not an Euler claim about the cone. -/
theorem ends_as_zero_sphere {r : ℕ} (hr : 0<r) :
 ((sliceEnds r).card:ℤ)=(Fintype.card (Fin 2):ℤ) := by rw [slice_two_ends hr]; norm_num

inductive Object
 | heldEnd (tick : ℕ) (position : ℤ)
 | configurationChart (coordinate : Fin 2)
 | defectEuler (surface : PMSubstrate.ImpedanceTerms.ClosedSurface)
 | orientation (sign : Bool)

def candidateOwner : Object → Subsystem
 | .heldEnd _ _ => .A
 | _ => .C

theorem candidate_is_A (t : ℕ) (x : ℤ) : candidateOwner (.heldEnd t x)=.A := rfl

theorem end_is_not_C_data (t : ℕ) (x : ℤ) (i : Fin 2)
 (S : PMSubstrate.ImpedanceTerms.ClosedSurface) (b : Bool) :
 Object.heldEnd t x≠.configurationChart i ∧ Object.heldEnd t x≠.defectEuler S ∧
 Object.heldEnd t x≠.orientation b := by simp

/-- Actual existing cone contains a nondegenerate slice; the time line does
not. Ownership here is the candidate typing above, not particle admission. -/
theorem candidate_present_only_with_space (shape : PersistencePremises.CausalCones.Shape) :
 (1,(-1:ℤ))∈LeadingSlots.spatialCone shape Delta ∧
 (1,(1:ℤ))∈LeadingSlots.spatialCone shape Delta ∧
 (1,(-1:ℤ))∉LeadingSlots.timeLine shape Delta ∧
 (1,(1:ℤ))∉LeadingSlots.timeLine shape Delta :=
 LeadingSlots.spatial_two_sides shape Delta (by norm_num [Delta_eq])

theorem positive_rate_not_full_retention {w Gamma : ℝ}
 (h : Corrections.RefreshRetention w Gamma) (hg : 0<Gamma) : 0<w ∧ w<1 := by
 change w=Real.exp (-Gamma) at h
 rw [h]
 refine ⟨Real.exp_pos _,?_⟩
 rw [←Real.exp_zero]
 exact Real.exp_lt_exp.2 (by linarith)

/-- A scalar floor/equality or sharing identity supplies no control
mechanism by itself. This repeats the existing price/mechanism obstruction. -/
theorem fixed_prices_leave_governor_free (x : ℝ) (hx : 0≤x) :
 (BoundaryCredits.fiveSameGovernorFree x hx .governor).events.net=x :=
 (BoundaryCredits.five_fixed_do_not_price_governor x hx).2

end PMFermionConstants.SubsystemAudit
