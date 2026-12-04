import PMFermionConstants.BoundaryIntervals

/-!
# Conditional interval coverage and the physical-readiness obstruction

Named premises, collected here (NONE globally asserted):
* held-cone/localization, family/tier map, isolation and boundary ownership;
* BoundaryReferenceShared, unit reference pricing and once-only parent funding;
* CompleteLegActivation, coupling-axis map, SubstrateLegIdentification, carried
  load/cadence and disjoint C ownership;
* BoundaryProtocolPricing, structural phase/baseline readout, kept-versus-parent
  lower work, independent Protocol execution or its overlap rule;
* GaussBonnet, degree-one covering, SpinHalfHolonomy and covering support;
* MarginQuantum, MarginRadius, refresh ticks, vacuum price, actual owner;
* payload/retention pricing and its independent load allocation;
* IntervalConvention: finite extra-symmetry and residual prices, wire-only
  versus full lower billing, point closure, saturated TOTAL booking;
* actual rate/reserve/load/price hypotheses supplying the top loss bound;
* common ElectronCalibration, scaling floors and all dimensional prices.

The interval theorem covers every admitted choice of this specified account
family. It does not prove the premises or exhaust physical sector mechanisms.
Six priced pillar slots additionally require a Governor price (and all other
unpriced work); gain/depth bounds alone supply none. Explicit ledgers below
have identical five slots and arbitrarily different Governor expenditure.
Thus the requested unconditional all-six readiness/finite numeric endpoints
is NOT established. Values exposes parameterized envelopes, not fitted defaults.
-/
noncomputable section
namespace PMFermionConstants.BoundaryCredits
open PMElementaryParticles
open PMSubstrate PMSubstrate.E8Values SectorCurrency CorrectionsII

structure Choices (c : IntervalConvention) where
 nested : NestedCase
 retention : Fin 3 → ℝ
 retention_nonneg : ∀ n,0≤ retention n
 retention_bounded : ∀ n,retention n≤1
 colourLegs : Fin 3 → ℕ
 legs_bound : ∀ n,colourLegs n≤ D
 colourProtocol : Fin 3 → ℝ
 protocol_nonneg : ∀ n,0≤ colourProtocol n
 protocol_bound : ∀ n,colourProtocol n≤ c.colourProtocolCap
 extra : Row → ℝ
 extra_bounds : ∀ r,c.extraLo r≤ extra r ∧ extra r≤ c.extraHi r
 topMass : ℝ
 top_nonneg : 0≤ topMass
 top_bounded : topMass≤ Corrections.linkBudget
 top_deficit : Corrections.linkBudget-topMass≤ c.topLoss

def includedTotal {c : IntervalConvention} (x : Choices c) : Row → ℝ
 | .e => electronTotal
 | .mu => muTotal+x.extra .mu
 | .tau => tauTotal x.nested+x.extra .tau
 | .d => colourTotal 0 (x.retention 0) (x.colourLegs 0) (x.colourProtocol 0)+x.extra .d
 | .s => colourTotal 1 (x.retention 1) (x.colourLegs 1) (x.colourProtocol 1)+x.extra .s
 | .b => colourTotal 2 (x.retention 2) (x.colourLegs 2) (x.colourProtocol 2)+x.extra .b
 | .t => x.topMass

theorem every_choice_in_raw_interval {c : IntervalConvention} (x : Choices c) (r : Row) :
 rawLo c r≤ includedTotal x r ∧ includedTotal x r≤ rawHi c r := by
 have hc (n : Fin 3) := colour_bounds n (x.retention_nonneg n) (x.retention_bounded n)
   (x.legs_bound n) (x.protocol_nonneg n) (x.protocol_bound n)
 cases r
 · exact ⟨le_rfl,le_rfl⟩
 · exact ⟨add_le_add le_rfl (x.extra_bounds .mu).1,add_le_add le_rfl (x.extra_bounds .mu).2⟩
 · exact ⟨add_le_add (tau_bounds x.nested).1 (x.extra_bounds .tau).1,
     add_le_add (tau_bounds x.nested).2 (x.extra_bounds .tau).2⟩
 · exact ⟨add_le_add (hc 0).1 (x.extra_bounds .d).1,add_le_add (hc 0).2 (x.extra_bounds .d).2⟩
 · exact ⟨add_le_add (hc 1).1 (x.extra_bounds .s).1,add_le_add (hc 1).2 (x.extra_bounds .s).2⟩
 · exact ⟨add_le_add (hc 2).1 (x.extra_bounds .b).1,add_le_add (hc 2).2 (x.extra_bounds .b).2⟩
 · change max 0 (Corrections.linkBudget-c.topLoss)≤ x.topMass ∧ x.topMass≤ Corrections.linkBudget
   exact ⟨max_le x.top_nonneg (by linarith [x.top_deficit]),x.top_bounded⟩

theorem every_choice_in_interval {c : IntervalConvention} (x : Choices c) (r : Row) :
 prediction (includedTotal x r)∈Set.Icc (boundaryIntervalLo c r) (boundaryIntervalHi c r) := by
 have h := every_choice_in_raw_interval x r
 exact ⟨div_le_div_of_nonneg_right h.1 electron_total_positive.le,
   div_le_div_of_nonneg_right h.2 electron_total_positive.le⟩

theorem electron_interval (c : IntervalConvention) :
 boundaryIntervalLo c .e=1 ∧ boundaryIntervalHi c .e=1 := by
 simp [boundaryIntervalLo,boundaryIntervalHi,rawLo,rawHi,prediction,electron_total_positive.ne']

/-- No choice of residual bounds or extra symmetry prices is justified by
already having five mechanisms. Every positive Governor price is possible
in this generic ledger class without changing any other slot. -/
def governorEntry (x : ℝ) (hx : 0≤ x) : SourcedEntry :=
 ⟨.native ⟨x⟩,.native ⟨0⟩,hx,le_rfl⟩

def fiveSameGovernorFree (x : ℝ) (hx : 0≤ x) : Pillar → SourcedEntry :=
 fun p => if p=.governor then governorEntry x hx else governorEntry 0 le_rfl

theorem five_fixed_do_not_price_governor (x : ℝ) (hx : 0≤ x) :
 (∀ p,p≠.governor → (fiveSameGovernorFree x hx p).events.net=0) ∧
 (fiveSameGovernorFree x hx .governor).events.net=x := by
 constructor
 · intro p hp; simp [fiveSameGovernorFree,hp,governorEntry,SourcedEntry.events,Entry.net,EventSource.events]
 · simp [fiveSameGovernorFree,governorEntry,SourcedEntry.events,Entry.net,EventSource.events]

/-- Monetary completeness is a NAMED physical allocation/reading, not derived
by filling an absent mechanism with zero. Source typing itself prices no event. -/
structure SixPillarReading {c : IntervalConvention} (x : Choices c) where
 slot : Row → Pillar → SourcedEntry
 reading : ∀ r,eventSum (fun p => (slot r p).events)=includedTotal x r

theorem complete_reading_covered {c : IntervalConvention} {x : Choices c}
 (h : SixPillarReading x) (r : Row) :
 prediction (eventSum (fun p => (h.slot r p).events))∈
 Set.Icc (boundaryIntervalLo c r) (boundaryIntervalHi c r) := by
 rw [h.reading]
 exact every_choice_in_interval x r

/-- Excluded labels have no constructor in the derived interval row type. -/
inductive RequestedRow | e | mu | tau | d | s | b | t | u | c deriving DecidableEq

def admittedRow : RequestedRow → Option Row
 | .e => some .e | .mu => some .mu | .tau => some .tau
 | .d => some .d | .s => some .s | .b => some .b | .t => some .t
 | .u | .c => none

theorem up_charm_not_derived : admittedRow .u=none ∧ admittedRow .c=none := ⟨rfl,rfl⟩

end PMFermionConstants.BoundaryCredits
