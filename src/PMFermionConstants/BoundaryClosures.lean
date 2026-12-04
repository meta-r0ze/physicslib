import PMFermionConstants.BoundaryAssembly
import PMConstants.PersistenceClosures

/-!
# Conditional mechanism closures, before any comparison

SingleExecution identifies lower x=0 services with the SAME paid execution
inside the upper record; geometry alone does not exclude a second tagged copy.
NoNestedFunder names the missing parent/other-holder execution fact. A vacuum
scalar or parent-fixed channel labels do not prove that fact; reference storage
and repeated defect-configuration regulation are different resources.

MinimalRegulation identifies primitive paid coordinate-site services with
those required by the admitted record. Under that identification any viable
restriction keeps all services, so Governor has zero additional removal saving.
TierPersistence alone requires label coverage, not an event-by-event clocked
service law; that physical bridge remains named. No ColourGovernorZero
assumption is used. This does not set arbitrary feedback work to zero.

WireLabelsAreConfiguration names the support-coordinate interpretation of the
existing scalar hop: three position wires and two boundary-reference wires.
Colour on its own cadence uses three position wires plus an independent time
coordinate; that time coordinate is not an extra scalar-hop wire. Full repair
activation remains the named converse from CorrectionsII.
-/
noncomputable section
namespace PMFermionConstants.BoundaryClosures
open PMElementaryParticles
open Finset PMSubstrate PMSubstrate.E8Values SectorCurrency
open SupportDimension CorrectionsII BoundaryCredits PersistenceMechanics

/-- [Named execution identification] The lower service has the same primitive
identity inside the upper execution; a tagged independent copy is excluded. -/
def SingleExecution {Op : Type*} (lower upper : Finset Op) : Prop := lower⊆upper

theorem localized_line_in_area {C : Type*} [DecidableEq C]
 {shape : PersistencePremises.CausalCones.Shape} {surface : Option PMSubstrate.ImpedanceTerms.ClosedSurface}
 {support : C → Localization.Tier} {reg : C → Localization.Tier → Finset Localization.Event}
 (h : Localization.LocalizationByBoundary shape surface support reg) (coords : Finset C) :
 SingleExecution (Localization.regulationEvents coords reg 1) (Localization.regulationEvents coords reg 2) :=
 Localization.executed_events_nested h coords (by decide +kernel)

/-- [Named holder identification] No parent/other payer maintains these
credited defect services. This is not inferred from the vacuum's scalar price. -/
def NoNestedFunder {Op : Type*} [DecidableEq Op] (lower maintained : Finset Op) : Prop :=
 Disjoint lower maintained

theorem no_credit_without_funder {Op : Type*} [DecidableEq Op] {lower maintained : Finset Op}
 (hn : NoNestedFunder lower maintained) (hL : lower.Nonempty) : ¬lower⊆maintained := by
 intro hs
 obtain ⟨x,hx⟩ := hL
 exact disjoint_left.1 hn hx (hs hx)

theorem same_services_not_disjoint {Op : Type*} [DecidableEq Op] {lower upper : Finset Op}
 (h : SingleExecution lower upper) (hL : lower.Nonempty) : ¬Disjoint lower upper := by
 intro hd
 obtain ⟨x,hx⟩ := hL
 exact disjoint_left.1 hd hx (h hx)

theorem repeated_label_costs_margin {B spent : ℝ} (h : spent<B) {N : ℕ} (hN : 0<N) :
 (B-spent)/(N+1)<(B-spent)/N := PMConstants.PersistenceClosures.repeat_lowers_margin h N hN

/-- Actual primitive identity must be supplied before this Economy comparison. -/
theorem duplicate_execution_costs {upper lower : ℝ} (hL : 0<lower) : upper<upper+lower := by linarith

/-- Kept-wire billing is the same U, not a second U+L execution. -/
theorem kept_wire_is_same_payer : tauCapacity .wireKeep=tauCapacity .samePayer ∧
 tauCapacity .samePayer=upperRecord ∧ keptPath .samePayer=true := by
 simp [tauCapacity,areaBase,wireLower,upperRecord,keptPath]
 ring

/-- Execution admissibility for the accounting cases: separate billing needs
separate primitive ownership; either credit needs a maintaining holder for
its sigma services. Neither is inferred from an enum constructor. -/
def NestedAdmissible {Op : Type*} [DecidableEq Op]
 (lower upper maintained : Finset Op) : NestedCase → Prop
 | .fullSeparate => Disjoint lower upper
 | .fullCredit | .wireCredit => lower⊆maintained
 | .wireKeep | .samePayer => True

theorem same_payer_selected {Op : Type*} [DecidableEq Op] {lower upper maintained : Finset Op}
 (h : SingleExecution lower upper) (hL : lower.Nonempty) (hf : NoNestedFunder lower maintained)
 (c : NestedCase) (hc : NestedAdmissible lower upper maintained c) :
 tauCapacity c=upperRecord ∧ keptPath c=true := by
 cases c
 · exact ⟨kept_wire_is_same_payer.1.trans kept_wire_is_same_payer.2.1,rfl⟩
 · exact False.elim (no_credit_without_funder hf hL hc)
 · exact False.elim (same_services_not_disjoint h hL hc)
 · exact False.elim (no_credit_without_funder hf hL hc)
 · exact ⟨rfl,rfl⟩

/-- [Named primitive-service identification] Required and paid regulation
are identical. Multipurpose repairs/temporal schedules need their own bridge. -/
def MinimalRegulation {Op : Type*} (required provision : Finset Op) : Prop := provision=required

theorem required_restriction_is_identity {Op : Type*} [DecidableEq Op]
 {required provision : Finset Op} (hm : MinimalRegulation required provision)
 (keep : Op → Prop) [DecidablePred keep] (viable : required⊆provision.filter keep) :
 provision.filter keep=provision ∧ provision\provision.filter keep=∅ := by
 change provision=required at hm
 have hs : provision⊆provision.filter keep := by simpa [hm] using viable
 have he := Subset.antisymm (filter_subset keep provision) hs
 exact ⟨he,by simp [he]⟩

theorem governor_zero {Op : Type*} [DecidableEq Op] {required provision : Finset Op}
 (hm : MinimalRegulation required provision) (keep : Op → Prop) [DecidablePred keep]
 (viable : required⊆provision.filter keep) (unitPrice : ℝ) :
 unitPrice*((provision\provision.filter keep).card:ℝ)=0 := by
 rw [(required_restriction_is_identity hm keep viable).2]
 simp

theorem restriction_removability_bound {Op : Type*} (provision : Finset Op)
 (keep : Op → Prop) [DecidablePred keep] : (provision.filter keep).card≤provision.card :=
 PersistencePremises.restriction_lowers provision keep

/-- [Named coordinate identification] The scalar hop uses these position and
boundary wires; the record's own time coordinate is outside this wire space. -/
def WireLabelsAreConfiguration (restoredWires : Finset (Fin 5)) : Prop :=
 restoredWires=BoundaryCredits.positionWires

theorem colour_three_wires {wires : Finset (Fin 5)} (h : WireLabelsAreConfiguration wires) :
 wires.card=D-1 ∧ wires.card=sigma-chi ∧ wires.card=3 := by
 rw [h,coordinate_split_counts.1]
 norm_num [D_eq,sigma_eq,chi_eq]

theorem colour_no_boundary_wires {wires : Finset (Fin 5)} (h : WireLabelsAreConfiguration wires) :
 Disjoint wires BoundaryCredits.boundaryWires := by
 rw [h]
 exact coordinate_split_counts.2.2.1

def colourCouplingLabels : Finset PMConstants.RegulatoryLabels.Label :=
 BoundaryCredits.positionWires.image (fun i => Sum.inr (Sum.inl i))

theorem colour_no_euler_labels : colourCouplingLabels.card=3 ∧
 ∀ b : Fin 2,Sum.inr (Sum.inr b)∉colourCouplingLabels := by decide +kernel

/-- Conditional active-position-wire contract at all tiers. No reference to
species data or a declared multiplicity table enters this count. -/
def colourToll : ℝ := toll (sigma-chi) causalCoupling

theorem colour_toll_formula : colourToll=3*causalCoupling/(1-causalCoupling) := by
 rw [colourToll,toll_formula]
 norm_num [sigma_eq,chi_eq]

def colourProtocolRange (n : Fin 3) : Set ℝ :=
 if n=0 then {0} else Set.Icc 0 Real.pi

theorem colour_protocol_range_nonempty (n : Fin 3) : (colourProtocolRange n).Nonempty := by
 refine ⟨0,?_⟩
 by_cases hn : n=0
 · simp [colourProtocolRange,hn]
 · simp [colourProtocolRange,hn,Real.pi_pos.le]

/-- Down and up are first-generation kernel labels, not floor predictions;
charm's held tier is not derived. Only these six labels are admitted here. -/
inductive IncludedRow | e | mu | tau | strange | bottom | top deriving DecidableEq, Repr

end PMFermionConstants.BoundaryClosures
