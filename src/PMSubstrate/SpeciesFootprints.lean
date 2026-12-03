import PersistenceMechanics.LedgerSigns
import PersistenceMechanics.Requirements
import PMSubstrate.OccupancyCost
import PMSubstrate.E8Values

/-!
# Charged lepton and quark footprints

These are the declared occupancy ledgers. Their costs are in electron units.
Use the same footprints for particle values and for thresholds in the running law.
A non-integral region count contributes its whole part to events. Its remaining part
stays in the residual.

## Comparison notes from the retired EP ledger track

These statements describe the declared formulas only. They do not derive
nested systems, a generation-to-depth map, or autonomous cycle costs.
* Tau subtracts sigma*Delta, exactly the muon leading term muonSweep.
  Its boundary multiplier is chi; its corrections do not inherit the muon's
  spin and feedback terms.
* Down-family leading terms are D*Delta^n/eta for n=0,1,2. Their corrections
  are sigma, chi*sigma and Delta^2*chi/sigma; they are not a repeated series.
* Up-family entries skip level 1. Charm scales the up leading term by
  Delta^2/(sigma-chi). Top drops eta and adds Delta^3/D; it is not simply
  Delta times charm. The anchorVolume term is Delta times anchorArea.
These are comparison ledgers. Particle costs must come from native recurring
patterns before comparison with these formulas or measured data.
-/

noncomputable section
namespace PMSubstrate.SpeciesFootprints
open PMSubstrate.E8Values PMSubstrate.OccupancyCost

namespace Lepton

/-! ## Tier ledgers -/

/-- Muon (Tier 1, line): sweep through the internal symmetry. -/
def muonSweep : ℝ := (Delta : ℝ) * (sigma : ℝ)
/-- Muon: topological anchor. -/
def muonAnchor : ℝ := (chi : ℝ)
/-- Muon: double-cover spin phase lag. -/
def muonSpinLag : ℝ := 2 * Real.pi
/-- Muon: vacuum feedback load `(χ+σ)·α/(1−α)`. -/
def muonFeedback : ℝ := ((chi + sigma : ℕ) : ℝ) * PMSubstrate.causalCoupling / (1 - PMSubstrate.causalCoupling)

/-- The declared line footprint holds `σΔ` clock events. -/
def muonFootprint : Footprint :=
  { events := sigma * Delta
    map := -1
    residual := -muonSpinLag + muonFeedback }

/-- [Premise] Muon mass in `m_e` units in the declared species ledger. -/
abbrev muon : ℝ := cost muonFootprint

/-- The muon is exactly the sum of its named tier costs. -/
theorem muon_ledger :
    muon = (Delta : ℝ) * (sigma : ℝ) - (chi : ℝ) - 2 * Real.pi +
      ((chi + sigma : ℕ) : ℝ) * PMSubstrate.causalCoupling / (1 - PMSubstrate.causalCoupling) := by
  norm_num [muon, muonFootprint, cost, muonSpinLag, muonFeedback,
    PMSubstrate.mapTerm, PMSubstrate.baseline, chi_eq]
  ring

/-- **The feedback load is the recursive loop's fixed point.** The total load of the
admittance ladder `x = (χ+σ)α + α·x` is `(χ+σ)α/(1−α)`. -/
theorem muonFeedback_fixpoint (hα : PMSubstrate.causalCoupling ≠ 1) :
    muonFeedback = ((chi + sigma : ℕ) : ℝ) * PMSubstrate.causalCoupling + PMSubstrate.causalCoupling * muonFeedback := by
  have h : 1 - PMSubstrate.causalCoupling ≠ 0 := sub_ne_zero.mpr (Ne.symm hα)
  unfold muonFeedback
  field_simp
  ring

/-- Tau (Tier 2, area): boundary cost over the causal area. -/
def tauBoundary : ℝ := (chi : ℝ) * (Delta : ℝ) ^ 2
/-- Tau: inherited linear core latency. -/
def tauCoreLatency : ℝ := (sigma : ℝ) * (Delta : ℝ)
/-- Tau: spacetime anchors. -/
def tauAnchors : ℝ := (D : ℝ) + (chi : ℝ)

/-- The area footprint holds `χΔ² − σΔ` clock events and deducts one Map charge. -/
def tauFootprint : Footprint :=
  { events := chi * Delta ^ 2 - sigma * Delta
    map := -1
    residual := -(D : ℝ) }

/-- [Premise] Tau mass in `m_e` units in the declared species ledger. -/
def tau : ℝ := cost tauFootprint

/-- The tau is exactly the sum of its named tier costs. -/
theorem tau_ledger :
    tau = (chi : ℝ) * (Delta : ℝ) ^ 2 - (sigma : ℝ) * (Delta : ℝ) -
      ((D : ℝ) + (chi : ℝ)) := by
  have count_cost (n : ℕ) :
      cost { events := n, map := -1, residual := -(D : ℝ) } =
        (n : ℝ) - (chi : ℝ) - (D : ℝ) := by
    have hm : PMSubstrate.mapTerm PMSubstrate.baseline = (chi : ℝ) := rfl
    simp [cost, hm, sub_eq_add_neg]
  have h : sigma * Delta ≤ chi * Delta ^ 2 := by
    rw [sigma_eq, Delta_eq, chi_eq]
    omega
  unfold tau tauFootprint
  rw [count_cost, Nat.cast_sub h, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
  ring

end Lepton

namespace Quark

/-- Per-cell overhead `η = 171/172`. -/
def η : ℝ := overhead

/-! ## Named tier costs (the paper's protocol ledger) -/

/-- Point anchor `D`. -/
def anchorPoint : ℝ := (D : ℝ)
/-- Internal-symmetry weight `σ`. -/
def symWeight : ℝ := (sigma : ℝ)
/-- Linear anchor `DΔ`. -/
def anchorLine : ℝ := (D : ℝ) * (Delta : ℝ)
/-- Additive double-symmetry drag `χσ = 2σ`. -/
def dragSym : ℝ := (chi : ℝ) * (sigma : ℝ)
/-- Areal anchor `DΔ²`. -/
def anchorArea : ℝ := (D : ℝ) * (Delta : ℝ) ^ 2
/-- Colour dilution `σ − χ`. -/
def colourDim : ℝ := (sigma : ℝ) - (chi : ℝ)
/-- Boundary-to-symmetry latency ratio `χ/σ`. -/
def latencyRatio : ℝ := (chi : ℝ) / (sigma : ℝ)
/-- Areal latency leak `Δ²χ/σ`. -/
def latencyTerm : ℝ := (Delta : ℝ) ^ 2 * latencyRatio
/-- Volumetric anchor `DΔ³`. -/
def anchorVolume : ℝ := (D : ℝ) * (Delta : ℝ) ^ 3
/-- Reciprocal capacity leak `1/D`. -/
def capLeak : ℝ := 1 / (D : ℝ)
/-- Volumetric capacity leak `Δ³/D`. -/
def capLeakTerm : ℝ := (Delta : ℝ) ^ 3 * capLeak

/-! The event field is the whole part of the leading term after overhead
and, for charm, colour dilution. The residual keeps its fractional part
and the remaining ledger charges. For top, take the whole part of
`Δ³(D + 1/D)`, its full leading term. These splits preserve the declared
formulas. The occupied regions still need to be derived. -/

def upFootprint : Footprint :=
  let leading := anchorPoint / η
  let whole := ⌊leading⌋₊
  { events := whole, residual := leading - whole }

def downFootprint : Footprint :=
  let leading := anchorPoint / η
  let whole := ⌊leading⌋₊
  { events := whole, residual := leading - whole + symWeight / η }

def strangeFootprint : Footprint :=
  let leading := anchorLine / η
  let whole := ⌊leading⌋₊
  { events := whole, residual := leading - whole + dragSym / η }

def charmFootprint : Footprint :=
  let leading := anchorArea / (η * colourDim)
  let whole := ⌊leading⌋₊
  { events := whole, residual := leading - whole }

def bottomFootprint : Footprint :=
  let leading := anchorArea / η
  let whole := ⌊leading⌋₊
  { events := whole, residual := leading - whole + latencyTerm / η }

def topFootprint : Footprint :=
  let leading := anchorVolume + capLeakTerm
  let whole := ⌊leading⌋₊
  { events := whole, residual := leading - whole }

abbrev up : ℝ := cost upFootprint
abbrev down : ℝ := cost downFootprint
abbrev strange : ℝ := cost strangeFootprint
abbrev charm : ℝ := cost charmFootprint
abbrev bottom : ℝ := cost bottomFootprint
abbrev top : ℝ := cost topFootprint

/-- The up quark is anchored to the spacetime manifold alone. -/
theorem up_ledger : up = anchorPoint / η := by
  simp [up, upFootprint, cost]

/-- The down quark carries the manifold anchor plus the internal symmetry weight. -/
theorem down_ledger : down = (anchorPoint + symWeight) / η := by
  simp [down, downFootprint, cost, add_div]
  ring

/-- The strange quark is a linear anchor plus the additive double-symmetry drag
`χσ = 2σ`. -/
theorem strange_ledger : strange = (anchorLine + dragSym) / η := by
  simp [strange, strangeFootprint, cost, add_div]
  ring

/-- The charm quark is an areal anchor diluted by the `σ − χ` colour dimensions. -/
theorem charm_ledger : charm = anchorArea / (η * colourDim) := by
  simp [charm, charmFootprint, cost]

/-- The bottom quark is an areal anchor plus the boundary-to-symmetry latency leak. -/
theorem bottom_ledger : bottom = (anchorArea + latencyTerm) / η := by
  simp [bottom, bottomFootprint, cost, add_div]
  ring

/-- The top quark is a volumetric anchor plus the reciprocal capacity leak
`Δ³/D`. -/
theorem top_ledger : top = anchorVolume + capLeakTerm := by
  simp [top, topFootprint, cost]

end Quark


namespace Grammar
open PersistenceMechanics
open LedgerSigns

/-! Tags below are EXPLICIT LEGACY READINGS, not a mechanism derived from a
sign. The generic rule validates a sign after a role is identified. It does
not decide whether an anchor is shared, whether spin removes transitions,
or which pillar pays a region/latency/noise cost. No unsupported real charge
is moved out of residual merely to give it a pillar label. -/

inductive Fermion | electron | muon | tau | up | down | strange | charm | bottom | top
 deriving DecidableEq, Repr

structure Term where
 name : String
 proposedPillar : Option Requirements.Pillar
 role : LedgerSigns.Role
 amount : ℝ
 mechanismCertified : Bool := false

def Term.value (t : Term) : ℝ := t.role.signed t.amount

def terms : Fermion → List Term
 | .electron => [⟨"unit",none,.provision,1,false⟩]
 | .muon => [⟨"sweep",some .capacity,.provision,Lepton.muonSweep,false⟩, ⟨"anchor",some .map,.sharedSaving,Lepton.muonAnchor,false⟩, ⟨"spinLag",some .protocol,.coordinationSaving,Lepton.muonSpinLag,false⟩, ⟨"feedback",none,.leak,Lepton.muonFeedback,false⟩]
 | .tau => [⟨"boundary",some .capacity,.provision,Lepton.tauBoundary,false⟩, ⟨"coreLatency",some .protocol,.coordinationSaving,Lepton.tauCoreLatency,false⟩, ⟨"spacetimeAnchor",some .map,.sharedSaving,(D:ℝ),false⟩, ⟨"boundaryAnchor",some .map,.sharedSaving,(chi:ℝ),false⟩]
 | .up => [⟨"anchorEta",some .capacity,.provision,Quark.anchorPoint/Quark.η,false⟩]
 | .down => [⟨"anchorEta",some .capacity,.provision,Quark.anchorPoint/Quark.η,false⟩, ⟨"symmetryEta",some .map,.provision,Quark.symWeight/Quark.η,false⟩]
 | .strange => [⟨"anchorEta",some .capacity,.provision,Quark.anchorLine/Quark.η,false⟩, ⟨"dragEta",some .protocol,.provision,Quark.dragSym/Quark.η,false⟩]
 | .charm => [⟨"anchorDilutedEta",some .capacity,.provision,Quark.anchorArea/(Quark.η*Quark.colourDim),false⟩]
 | .bottom => [⟨"anchorEta",some .capacity,.provision,Quark.anchorArea/Quark.η,false⟩, ⟨"latencyEta",some .toll,.leak,Quark.latencyTerm/Quark.η,false⟩]
 | .top => [⟨"volume",some .capacity,.provision,Quark.anchorVolume,false⟩, ⟨"capLeak",some .capacity,.leak,Quark.capLeakTerm,false⟩]

def particles : List Fermion := [.electron,.muon,.tau,.up,.down,.strange,.charm,.bottom,.top]

def annotatedCost (p : Fermion) : ℝ := ((terms p).map Term.value).sum

/-- Named DECLARED region reference; physical baseline admission is open. -/
def baselineName : Fermion → String
 | .electron => "one-event unit reference"
 | .muon => "full line sweep reference"
 | .tau => "full areal boundary reference"
 | .up | .down => "point anchor with eta overhead"
 | .strange => "line anchor with eta overhead"
 | .charm => "colour-diluted area anchor with eta overhead"
 | .bottom => "area anchor with eta overhead"
 | .top => "volume anchor reference"

def baselineAmount (p : Fermion) : ℝ := ((terms p).head?.getD ⟨"empty",none,.provision,0,false⟩).amount

def provisionAmount (t : Term) : ℝ := match t.role with
 | .provision | .leak => t.amount
 | _ => 0

def savingAmount (t : Term) : ℝ := match t.role with
 | .sharedSaving | .coordinationSaving => t.amount
 | _ => 0

/-- Every declared account has the same baseline+provisions-savings grammar.
Its baseline/role choices are declared tags, not derived particle mechanisms. -/
theorem baseline_form (p : Fermion) : annotatedCost p = baselineAmount p +
    (((terms p).tail.map provisionAmount).sum) - (((terms p).tail.map savingAmount).sum) := by
 cases p <;> simp [annotatedCost,baselineAmount,terms,provisionAmount,savingAmount,
   Term.value,LedgerSigns.Role.signed] <;> ring

def legacyCost : Fermion → ℝ
 | .electron => OccupancyCost.cost {events := 1}
 | .muon => Lepton.muon
 | .tau => Lepton.tau
 | .up => Quark.up
 | .down => Quark.down
 | .strange => Quark.strange
 | .charm => Quark.charm
 | .bottom => Quark.bottom
 | .top => Quark.top

/-- Exact preservation for all nine declared values. These equalities do not
turn the proposed pillar/role tags into physical mechanism certificates. -/
theorem values_unchanged (p : Fermion) : annotatedCost p=legacyCost p := by
 cases p <;>
   simp [annotatedCost,legacyCost,terms,Term.value,LedgerSigns.Role.signed,
     Lepton.muon_ledger,Lepton.tau_ledger,Quark.up_ledger,Quark.down_ledger,
     Quark.strange_ledger,Quark.charm_ledger,Quark.bottom_ledger,Quark.top_ledger,
     Lepton.muonSweep,Lepton.muonAnchor,Lepton.muonSpinLag,Lepton.muonFeedback,
     Lepton.tauBoundary,Lepton.tauCoreLatency,OccupancyCost.cost_oneEvent,add_div] <;> ring

/-- Every magnitude is nonnegative; signs are comparisons, not negative
primitive expenditure. Roles/pillars still need the physical baseline. -/
theorem magnitudes_nonnegative (p : Fermion) : ∀ t∈terms p, 0≤t.amount := by
 have hα := causalCoupling_bounds.1
 have hd : 0<1-causalCoupling := sub_pos.mpr causalCoupling_bounds.2
 cases p <;>
   norm_num [terms,Lepton.muonSweep,Lepton.muonAnchor,Lepton.muonSpinLag,
     Lepton.muonFeedback,Lepton.tauBoundary,Lepton.tauCoreLatency,
     Quark.anchorPoint,Quark.anchorLine,Quark.anchorArea,Quark.anchorVolume,
     Quark.η,Quark.symWeight,Quark.dragSym,Quark.colourDim,Quark.latencyTerm,
     Quark.latencyRatio,Quark.capLeakTerm,Quark.capLeak,D_eq,Delta_eq,sigma_eq,
     chi_eq,overhead_eq]
 repeat' constructor
 all_goals positivity

/-- Twelve implementation residual pieces remain unassigned to mechanisms.
Fractional leading remainders are accounting splits, not new physical costs. -/
def legacyFootprint : Fermion → Footprint
 | .electron => {events := 1}
 | .muon => Lepton.muonFootprint
 | .tau => Lepton.tauFootprint
 | .up => Quark.upFootprint
 | .down => Quark.downFootprint
 | .strange => Quark.strangeFootprint
 | .charm => Quark.charmFootprint
 | .bottom => Quark.bottomFootprint
 | .top => Quark.topFootprint

def leadingFraction (x : ℝ) : ℝ := x-(⌊x⌋₊:ℝ)

def residualPieces : Fermion → List (String × ℝ)
 | .electron => []
 | .muon => [("muon.spinLag",-Lepton.muonSpinLag),("muon.feedback",Lepton.muonFeedback)]
 | .tau => [("tau.spacetimeAnchor",-(D:ℝ))]
 | .up => [("up.leadingFraction",leadingFraction (Quark.anchorPoint/Quark.η))]
 | .down => [("down.leadingFraction",leadingFraction (Quark.anchorPoint/Quark.η)),
     ("down.symmetryEta",Quark.symWeight/Quark.η)]
 | .strange => [("strange.leadingFraction",leadingFraction (Quark.anchorLine/Quark.η)),
     ("strange.dragEta",Quark.dragSym/Quark.η)]
 | .charm => [("charm.leadingFraction",leadingFraction (Quark.anchorArea/(Quark.η*Quark.colourDim)))]
 | .bottom => [("bottom.leadingFraction",leadingFraction (Quark.anchorArea/Quark.η)),
     ("bottom.latencyEta",Quark.latencyTerm/Quark.η)]
 | .top => [("top.combinedLeadingFraction",leadingFraction (Quark.anchorVolume+Quark.capLeakTerm))]

/-- The retained pieces exactly exhaust each original implementation residual. -/
theorem residuals_exact (p : Fermion) : (legacyFootprint p).residual=
    ((residualPieces p).map Prod.snd).sum := by
 cases p <;>
   dsimp only [legacyFootprint,residualPieces,leadingFraction,Lepton.muonFootprint,
     Lepton.tauFootprint,Quark.upFootprint,Quark.downFootprint,Quark.strangeFootprint,
     Quark.charmFootprint,Quark.bottomFootprint,Quark.topFootprint,
     List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
 all_goals simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]

def residualExceptions : List String := (particles.flatMap residualPieces).map Prod.fst

def mechanismExceptions : ℕ :=
 ((particles.flatMap terms).filter fun t => !t.mechanismCertified).length

theorem exception_counts :
    (particles.flatMap terms).length=19 ∧ mechanismExceptions=19 ∧
      residualExceptions.length=12 := by decide +kernel

end Grammar

end PMSubstrate.SpeciesFootprints
