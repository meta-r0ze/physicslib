import PMFermionConstants.Corrections
import PMElementaryParticles.Catalogue

/-!
# Coupling legs and exclusive C reflection ownership

ChannelIsIdentity names the record-to-hop identification: channel identity is
fixed, and the per-coupling restoration template contains all wire and
boundary labels. The second clause is explicit: fixing channel identity alone
allows a constant hop and does NOT force seven independent repairs. A link's
channel-coordinate deviation may still be nonzero; only this record's identity
is fixed. No scalar link label or scalar first-order deviation is deleted.
This is a FULL-SUPPORT template audit. CorrectionsII uses current restored
support with LegActivation; this older all-tier contract is not a second
physical law and cannot describe that same point-tier active execution.

ReflectionOwnership interprets SectorLedger's otherwise opaque named Prop
as disjoint primitive A/C executions, with reflection owned by C. Only booking
THOSE SAME primitives into A double-books. A different A correction with an
equal numerical count need not double-book and does not determine C legs.
-/
noncomputable section
namespace PMFermionConstants.Corrections
open PMElementaryParticles
open PMConstants.PacketGaugeActions
open Finset PMSubstrate PMSubstrate.E8Values SectorCurrency
open PMConstants.RegulatoryLabels

/-- Template values, not joint configurations or held spatial sites. -/
def couplingLabels : Finset Label :=
 (univ : Finset (Fin 5 ⊕ Fin 2)).image Sum.inr

/-- [Named per-coupling identity/restoration contract] All remaining template
labels are independently regulated. That admission is NOT bare identity. -/
structure ChannelIsIdentity (channel : Channels) (index : Channels ≃ Fin 16) (hop : ℕ → Hop) (legs : ℕ → Finset Label) : Prop where
 fixed : ∀ tick,(hop tick).1=index channel
 template : ∀ tier,legs tier=couplingLabels

theorem coupling_label_count : couplingLabels.card=sigma+chi ∧ couplingLabels.card=7 := by
 decide +kernel

theorem fermion_legs {channel : Channels} {index : Channels ≃ Fin 16} {hop : ℕ → Hop} {legs : ℕ → Finset Label}
 (h : ChannelIsIdentity channel index hop legs) (tier : ℕ) : (legs tier).card=sigma+chi ∧ (legs tier).card=7 := by
 rw [h.template]
 exact coupling_label_count

theorem identity_fixed {channel : Channels} {index : Channels ≃ Fin 16} {hop : ℕ → Hop} {legs : ℕ → Finset Label}
 (h : ChannelIsIdentity channel index hop legs) (i j : ℕ) : (hop i).1=(hop j).1 := by
 rw [h.fixed,h.fixed]

/-- Bare fixed identity is compatible with no value changes at all. -/
theorem bare_identity_not_leg_count (channel : Channels) (index : Channels ≃ Fin 16) :
 ∃ hop : ℕ → Hop,(∀ tick,(hop tick).1=index channel) ∧ ∀ i j,hop i=hop j := by
 exact ⟨fun _ => (index channel,0,0),fun _ => rfl,fun _ _ => rfl⟩

theorem scalar_fermion_consistency :
 nu+(sigma+chi)=23 ∧ Fintype.card Label=nu+couplingLabels.card := by
 constructor
 · norm_num [nu_eq,sigma_eq,chi_eq]
 · rw [nu_eq,coupling_label_count.2]
   exact PMConstants.RegulatoryLabels.label_count.2

/-- Fixing a channel state does not remove scalar-link deviations on it. -/
theorem channel_link_deviation (c : Fin 16) :
 deviation (fun x => if x=Sum.inl c then 1 else 0) (hopThrough (Sum.inl c))=1 :=
 indicator_deviation _

/-- [Named interpretation of disjointPrimitiveOwnership] Supply actual
primitive identities before inferring anything from the opaque field. -/
structure ReflectionOwnership {Op : Type*} [DecidableEq Op] (o : OpenMechanisms)
 (A C reflection : Finset Op) : Prop where
 disjoint : o.disjointPrimitiveOwnership → Disjoint A C
 belongs_C : reflection⊆C

theorem A_booking_double_spends {Op : Type*} [DecidableEq Op] {o : OpenMechanisms}
 {A C reflection : Finset Op} (h : ReflectionOwnership o A C reflection)
 (owned : o.disjointPrimitiveOwnership) (hex : reflection.Nonempty) : ¬reflection⊆A := by
 intro hb
 obtain ⟨e,he⟩ := hex
 exact (disjoint_left.1 (h.disjoint owned)) (hb he) (h.belongs_C he)

theorem assembly_A_booking_double_spends {Op : Type*} [DecidableEq Op]
 {base : PersistenceMechanics.LedgerSigns.Ledger Unit} {sector : SectorLedger base}
 {o : OpenMechanisms} {phase y B a : ℝ}
 (ready : AssemblyReady sector o phase y B a) {A C reflection : Finset Op}
 (owned : ReflectionOwnership o A C reflection) (hex : reflection.Nonempty) : ¬reflection⊆A :=
 A_booking_double_spends owned ready.ownership hex

/-- A constant SAME-cardinality leg probe is not an execution identity map. -/
theorem equal_counts_can_be_disjoint :
 Disjoint ({false} : Finset Bool) {true} ∧ ({false} : Finset Bool).card=({true} : Finset Bool).card := by
 decide +kernel

def couplingToll (P a : ℝ) : ℝ := MassInterface.leakDraw couplingLabels.card (P*a) a

theorem toll_value (P a : ℝ) : couplingToll P a=(sigma+chi:ℕ)*P*a/(1-a) := by
 rw [couplingToll,MassInterface.leakDraw,coupling_label_count.1]
 ring

theorem toll_unit_fixedpoint {a : ℝ} (ha : a<1) :
 couplingToll 1 a=(sigma+chi:ℕ)*a+a*couplingToll 1 a := by
 rw [toll_value]
 field_simp [show 1-a≠0 by linarith]
 ring

theorem toll_fixedpoint_unique {a x P : ℝ} (ha : a<1)
 (hx : x=(sigma+chi:ℕ)*P*a+a*x) : x=couplingToll P a := by
 rw [toll_value]
 apply (eq_div_iff (by linarith : 1-a≠0)).2
 nlinarith

theorem substrate_toll_series {a : ℝ} (hi : MassInterface.SubstrateLegIdentification a) :
 (∑ _ : Fin couplingLabels.card,∑' n : ℕ,a^(n+1))=couplingToll 1 a := by
 have hb := MassInterface.substrate_leg_admissible hi
 rw [MassInterface.L_leg_series _ _ hb.1.le hb.2,toll_value,coupling_label_count.1]
 ring

theorem toll_load_scaling (P a : ℝ) : couplingToll P a=P*couplingToll 1 a := by
 rw [toll_value,toll_value]
 ring

theorem positive_toll {a P : ℝ} (ha : 0<a) (ha1 : a<1) (hP : 0<P) : 0<couplingToll P a := by
 rw [toll_value]
 have hc : 0<(sigma+chi:ℕ) := by norm_num [sigma_eq,chi_eq]
 positivity

/-- C reflection entry uses the existing dimension-tagged reflected-load
currency; the carried event load P stays symbolic. -/
def cToll (P a : ℝ) (hP : 0≤P) (ha : 0≤a) (ha1 : a<1) : SourcedEntry :=
 ⟨.reflection ⟨P⟩ ⟨a⟩ couplingLabels.card ha ha1,.native ⟨0⟩,
   reflected_provision hP ha ha1 _,le_rfl⟩

theorem c_toll_events (P a : ℝ) (hP : 0≤P) (ha : 0≤a) (ha1 : a<1) :
 (cToll P a hP ha ha1).events.net=couplingToll P a := by
 simp [cToll,SourcedEntry.events,Entry.net,EventSource.events,reflectedCost,couplingToll,MassInterface.leakDraw]
 ring

/-- Fill C Toll only. A's floor and all other supplied entries are preserved. -/
def fillCToll (P a : ℝ) (hP : 0≤P) (ha : 0≤a) (ha1 : a<1)
 (other : Subsystem → Pillar → SourcedEntry) : Subsystem → Pillar → SourcedEntry :=
 fun s p => if s=.C ∧ p=.toll then cToll P a hP ha ha1 else other s p

theorem filled_C_toll (P a : ℝ) (hP : 0≤P) (ha : 0≤a) (ha1 : a<1)
 (other : Subsystem → Pillar → SourcedEntry) :
 (fillCToll P a hP ha ha1 other .C .toll).events.net=couplingToll P a := by
 simpa [fillCToll] using c_toll_events P a hP ha ha1

theorem other_slots_preserved (P a : ℝ) (hP : 0≤P) (ha : 0≤a) (ha1 : a<1)
 (other : Subsystem → Pillar → SourcedEntry) (s : Subsystem) (p : Pillar)
 (h : ¬(s=.C ∧ p=.toll)) : fillCToll P a hP ha ha1 other s p=other s p := by
 simp [fillCToll,h]

/-- If this SAME carried load funds Toll from the retained reserve, a draw
constraint is necessary. Small retention does not itself waive a positive Toll. -/
theorem toll_reserve_constraint {P a reserve w tau price W R Gamma c : ℝ}
 (hP : 0<P) (hw : RefreshRetention w Gamma) (hc : c≤Gamma)
 (hi : LeadingSlots.ReserveMarginIdentification reserve w tau price W R)
 (hcost : 0≤SectorMargin.refreshCost tau price W R)
 (draw : couplingToll P a≤reserve) :
 couplingToll 1 a≤Real.exp (-c)*SectorMargin.refreshCost tau price W R/P := by
 apply (le_div_iff₀ hP).2
 change reserve=w*SectorMargin.refreshCost tau price W R at hi
 rw [mul_comm,←toll_load_scaling]
 exact draw.trans (hi.le.trans (mul_le_mul_of_nonneg_right (retention_upper hw hc) hcost))

end PMFermionConstants.Corrections
