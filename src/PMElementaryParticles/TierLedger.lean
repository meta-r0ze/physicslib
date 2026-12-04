import PMElementaryParticles.ProtocolDynamics
import PMSubstrate.PersistencePremises
import PMSubstrate.SpeciesFootprints
import PMConstants.CarrierDirectionRegister

/-! **Tier ledger.**

The four declared tier labels are 0 through 3. The lower held levels 0, 1, 2
use point, worldline and one-spatial-dimensional cone geometry under the named
occupation/price premise. Tier 3 is the BUDGET LEVEL (interface saturation),
not a held-cone count: LeadingSlots.zero_reserve_mass proves M=B from the
admissible zero-reserve interface and mass readouts. No particle identification
or absence of occupied geometry follows from that composition.

The existing `TierLadder` all-cone predicate is retained as a HYPOTHETICAL
geometric audit, including its rejected tier-3 extension. Its lower-tier
consequences remain conditional; it is not the physical premise of the
saturated budget branch. Neither two-spatial-dimensional cone equals Delta^3.
The declared [Premise] ledger assigns each base protocol a subset:

```
up-type       0, 2, 3
down-type     0, 1, 2
electron      0, 1, 2
neutrino      0, 1, 2
```

The per-tier mass/decay status is a provenance ledger, not a derivation.  A
status records what the current library proves: `e8`, `comparison`, `partial`,
`blocked`, `notModeled`, or `stable`.

**Legacy audit status.** The tier sets are retained as a declared ledger and are
not derived by the persistence rebuild. The bit-ring trace has no
address-to-tier bit. Status: consistent premise, not contradicted.

The isolated-excitation trace books a label Toll on a 43-tick receiver period.
It carries no address-to-tier bit, so it does not replace this assignment.
The tier sets stay premises; `wireTier` still takes the identification as an
explicit input.

## Step counts checked against the tier hierarchy

The vector, spinor and conjugate-spinor signatures are `(7,7,2)`, `(4,4,0)` and `(4,4,8)`.
Each triple counts forward, backward and silent crossings.

The step statistics on one 43-ring cannot give the hierarchy. Every coset has forward = backward, so a uniform walk has no
drift. Its period cost scales with `1/p_move` (`7/8`, `1`, `1/2`): ratios at
most `2`. A no-backtrack period scales as `p_fwd^43`: ratios `(8/7)^43 ≈ 312`
and `(7/4)^43 ≈ 2.8×10¹⁰`, not powers of `Δ`. The ledgers need the leading
power `Δⁿ` (point, line, area, volume), so the rule must give each program a
whole number `n`. It cannot depend on the generation only: lepton and down
tiers are `{0,1,2}` but up tiers are `{0,2,3}` (`TierLedger.tiersFor`).
-/

noncomputable section
namespace PMElementaryParticles.TierLedger

open PMElementaryParticles.ProtocolInventory
open PMElementaryParticles.ProtocolDynamics

/-- Provenance status for a tier row. -/
inductive Provenance
  | e8
  | comparison
  | partialE8
  | blocked
  | notModeled
  | stable
  deriving DecidableEq, Repr

def t0 : Tier := ⟨0, by decide⟩
def t1 : Tier := ⟨1, by decide⟩
def t2 : Tier := ⟨2, by decide⟩
def t3 : Tier := ⟨3, by decide⟩

/-- Allowed tiers for up-type quarks. -/
def upTiers : List Tier := [t0, t2, t3]

/-- Allowed tiers for down-type quarks. -/
def downTiers : List Tier := [t0, t1, t2]

/-- Allowed tiers for the electron protocol. -/
def electronTiers : List Tier := [t0, t1, t2]

/-- Allowed tiers for the neutrino protocol. -/
def neutrinoTiers : List Tier := [t0, t1, t2]

/-- [Premise] The declared subset of a base protocol. -/
def tiersFor : BaseProtocol → List Tier
  | .up => upTiers
  | .down => downTiers
  | .electron => electronTiers
  | .neutrino => neutrinoTiers

theorem upTiers_length : upTiers.length = 3 := rfl
theorem downTiers_length : downTiers.length = 3 := rfl
theorem electronTiers_length : electronTiers.length = 3 := rfl
theorem neutrinoTiers_length : neutrinoTiers.length = 3 := rfl

/-- [Premise] Assignment of the three wire addresses for the selected protocol. -/
abbrev WireTierAssignment := BaseProtocol → Fin 3 → Tier

/-- Use a supplied assignment for the physical tier lookup. No address
is inferred from the order of the declared ledger. -/
def wireTier (identify : WireTierAssignment) (protocol : BaseProtocol) (address : Fin 3) : Tier :=
  identify protocol address

/-- These rows certify the arithmetic of the declared ledger. Physical
identification with a wire mode remains a premise. -/
def massProvenance : State → Provenance
  | (.neutrino, _) => Provenance.blocked
  | (protocol, t) =>
      if t ∈ tiersFor protocol then Provenance.partialE8 else Provenance.notModeled

/-- Decay provenance of a protocol state. -/
def decayProvenance : State → Provenance
  | (.up, t) => if t.val = 3 then Provenance.blocked else Provenance.notModeled
  | (.down, _) => Provenance.notModeled
  | (.electron, t) =>
      if t.val = 0 then Provenance.stable
      else if t.val = 1 then Provenance.e8
      else if t.val = 2 then Provenance.partialE8
      else Provenance.notModeled
  | (.neutrino, _) => Provenance.blocked


end PMElementaryParticles.TierLedger

namespace PMElementaryParticles.TierLedger
open PMElementaryParticles.ProtocolDynamics
open PMSubstrate PMSubstrate.E8Values PMSubstrate.PersistencePremises
open PMSubstrate.PersistencePremises.CausalCones

/-- Geometric event count, not a selected mass or occupied particle state. -/
def tierConeCount (shape : Shape) (tier : Tier) : ℕ :=
 if tier.val=0 then 1 else (cone shape (tier.val-1) Delta).card

theorem tier_count_succ (shape : Shape) (n : ℕ) (hn : n+1<4) :
 tierConeCount shape ⟨n+1,hn⟩=(cone shape n Delta).card := by
 unfold tierConeCount
 simp only [Fin.val_mk,Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,ite_false]
 exact congrArg (fun k => (cone shape k Delta).card) (by omega : n+1-1=n)

theorem tier_count_one (shape : Shape) : tierConeCount shape t1=(cone shape 0 Delta).card := by
 simpa only [t1] using tier_count_succ shape 0 (by decide +kernel)

theorem tier_count_two (shape : Shape) : tierConeCount shape t2=(cone shape 1 Delta).card := by
 simpa only [t2] using tier_count_succ shape 1 (by decide +kernel)

theorem tier_count_three (shape : Shape) : tierConeCount shape t3=(cone shape 2 Delta).card := by
 simpa only [t3] using tier_count_succ shape 2 (by decide +kernel)

/-- [Hypothetical all-cone audit, F2] A tier's leading Capacity account holds its full
one-period (tier-1)-spatial-dimensional cone, at one event price per held event.
Tier zero instead holds one event. This is not the full corrected ledger and
not a derivation of physical occupation or of the event-to-rest-phase bridge.
Do not apply its tier-3 cone clause to the saturated budget-level reading. -/
def TierLadder (shape : Shape) (capacity : Tier → ℝ) : Prop :=
 ∀ tier, capacity tier=(tierConeCount shape tier : ℝ)*OccupancyCost.cost {events := 1}

/-!
## Leading Capacity table (declared multiplicities)

| Particle | Tier | Multiplicity | Cone count | Declared leading expression | Full ledger |
| --- | --- | --- | --- | --- | --- |
| e | 0 | 1 (unit) | 1 | 1 | one event |
| mu | 1 | sigma (direction register) | Delta | sigma*Delta | Lepton.muon |
| tau | 2 | chi (boundary labels) | Delta^2 | chi*Delta^2 | Lepton.tau |
| u | 0 | D/eta (anchors, overhead) | 1 | D/eta | Quark.up |
| d | 0 | D/eta | 1 | D/eta | Quark.down |
| s | 1 | D/eta | Delta | D*Delta/eta | Quark.strange |
| c | 2 | D/(eta*(sigma-chi)) | Delta^2 | D*Delta^2/(eta*(sigma-chi)) | Quark.charm |
| b | 2 | D/eta | Delta^2 | D*Delta^2/eta | Quark.bottom |
| t | 3 (declared label) | D (declared) | budget level needs no cone; old all-cone audit below | declared D*Delta^3 unchanged; B is a conditional budget readout | Quark.top |

Full ledger names above are in SpeciesFootprints. Eta overhead and charm
colour dilution remain declared factors. Data-over-leading ratios belong only
to tools/diagnostics/tier_ladder, not to the Lean model or this premise.
Capacity's held organizing powers Delta^n agree through tier 2. The physical
tier-3 reading is interface budget B under the named conditions, not a volume
replacement selected from this declared table. The old cone mismatch remains
a conditional audit. Within this organizing reading the remaining up-type
held-tier skip question is charm versus strange. That identification and all
multiplicities remain open; this table is not a derivation target.
-/

/-- Consequences of the named premise, with no per-particle corrections. -/
theorem leading_tiers {shape : Shape} {capacity : Tier → ℝ} (h : TierLadder shape capacity) :
 capacity t0=1 ∧ capacity t1=Delta ∧ capacity t2=(Delta:ℝ)^2 := by
 have h0 := h t0
 have h1 := h t1
 have h2 := h t2
 rw [show tierConeCount shape t0=1 from rfl,Nat.cast_one] at h0
 rw [tier_count_one shape] at h1
 rw [tier_count_two shape] at h2
 rw [OccupancyCost.cost_oneEvent,mul_one] at h0
 rw [cone_zero,OccupancyCost.cost_oneEvent,mul_one] at h1
 rw [cone_one,OccupancyCost.cost_oneEvent,mul_one,Nat.cast_pow] at h2
 exact ⟨h0,h1,h2⟩

/-- Named multiplicity identifications; the direction/boundary register
cardinalities do not prove that a particle occupies one cone per label. -/
structure LeptonMultiplicities (muonLines tauCones : ℕ) : Prop where
 muon_directions : muonLines=(PMConstants.CarrierDirectionRegister.directionRegister true).card
 tau_boundary : tauCones=chi

/-- One line per interaction direction and one tier-2 cone per boundary label,
IF those multiplicity identifications and TierLadder are admitted. -/
theorem lepton_leading {shape : Shape} {capacity : Tier → ℝ}
 (h : TierLadder shape capacity) {muonLines tauCones : ℕ}
 (multiplicity : LeptonMultiplicities muonLines tauCones) :
 (muonLines:ℝ)*capacity t1=SpeciesFootprints.Lepton.muonSweep ∧
 (tauCones:ℝ)*capacity t2=SpeciesFootprints.Lepton.tauBoundary := by
 have hm : muonLines=sigma := multiplicity.muon_directions.trans
   PMConstants.CarrierDirectionRegister.line_register_card
 rw [hm,multiplicity.tau_boundary,(leading_tiers h).2.1,(leading_tiers h).2.2]
 exact ⟨by unfold SpeciesFootprints.Lepton.muonSweep; ring,rfl⟩

/-- D anchors is a named multiplicity, not a selected quark occupation. -/
def AnchorMultiplicity (anchors : ℕ) : Prop := anchors=D

/-- The three undiluted quark leading regions are D anchors times the tier
count over eta. Charm also has its separate declared colour dilution. -/
theorem quark_leading {shape : Shape} {capacity : Tier → ℝ}
 (h : TierLadder shape capacity) {anchors : ℕ} (ha : AnchorMultiplicity anchors) :
 (anchors:ℝ)*capacity t0/SpeciesFootprints.Quark.η=SpeciesFootprints.Quark.anchorPoint/SpeciesFootprints.Quark.η ∧
 (anchors:ℝ)*capacity t1/SpeciesFootprints.Quark.η=SpeciesFootprints.Quark.anchorLine/SpeciesFootprints.Quark.η ∧
 (anchors:ℝ)*capacity t2/SpeciesFootprints.Quark.η=SpeciesFootprints.Quark.anchorArea/SpeciesFootprints.Quark.η := by
 change anchors=D at ha
 rw [ha,(leading_tiers h).1,(leading_tiers h).2.1,(leading_tiers h).2.2]
 simp [SpeciesFootprints.Quark.anchorPoint,SpeciesFootprints.Quark.anchorLine,
   SpeciesFootprints.Quark.anchorArea]

theorem tier_three_formulas :
 tierConeCount .diamond t3=(2*Delta^3+Delta)/3 ∧
 tierConeCount .box t3=(4*Delta^3-Delta)/3 :=
 by
 rw [tier_count_three .diamond,tier_count_three .box]
 exact ⟨cone_diamond_two Delta,cone_box_two Delta⟩

/-- Consequence of the hypothetical ALL-CONE extension, not the tier-3
budget-level reading. -/
theorem leading_three {shape : Shape} {capacity : Tier → ℝ} (h : TierLadder shape capacity) :
 capacity t3= if shape=.diamond then (53019:ℝ) else 105995 := by
 have hc := h t3
 rw [tier_count_three shape] at hc
 cases shape
 · rw [(delta_counts .diamond).2.2.1,OccupancyCost.cost_oneEvent,mul_one] at hc
   simpa using hc
 · rw [(delta_counts .box).2.2.2,OccupancyCost.cost_oneEvent,mul_one] at hc
   simpa using hc

/-- Tier three fails both the plain Delta^3 count and the legacy D*Delta^3
volume. D copies of either two-dimensional cone also fail the legacy volume.
The all-cone extension is not the saturated tier-3 reading. The remaining
held-tier skip (charm versus strange) and conjugate-link mechanism stay open. -/
theorem top_ladder_mismatch {shape : Shape} {capacity : Tier → ℝ} (h : TierLadder shape capacity) :
 capacity t3≠(Delta:ℝ)^3 ∧ capacity t3≠SpeciesFootprints.Quark.anchorVolume ∧
 (D:ℝ)*capacity t3≠SpeciesFootprints.Quark.anchorVolume := by
 have hc := leading_three h
 cases shape <;> simp at hc <;>
   rw [hc,SpeciesFootprints.Quark.anchorVolume,D_eq,Delta_eq] <;> norm_num

/-- An event-count Capacity premise still needs the F2 currency bridge.
The existing massEvents definition alone selects no phase for the held cone. -/
theorem tier_phase_bridge {shape : Shape} {capacity : Tier → ℝ} (h : TierLadder shape capacity)
 (tier : Tier) (phasePerTick : ℝ) :
 capacity tier=OccupancyCost.massEvents phasePerTick ↔
 (tierConeCount shape tier:ℝ)=(Delta:ℝ)*phasePerTick := by
 rw [h tier,OccupancyCost.cost_oneEvent,mul_one,OccupancyCost.massEvents_eq]

end PMElementaryParticles.TierLedger
