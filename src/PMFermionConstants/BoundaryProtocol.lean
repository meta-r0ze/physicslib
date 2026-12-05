import PMFermionConstants.BoundaryCredits

/-!
# Boundary freshness and the Governor entry

* `P3_fresh_two`: the coordinates first regulated at tier two are the boundary family. They
  belong to C, so A adds none at tier two (`TierTwoGap`).
* `governorEntry`: a record's Governor ledger entry (`Coefficients`); `five_fixed_do_not_price_governor`
  shows five fixed pillars do not price the sixth.

The v1 Protocol/interval accounting that lived here is retired (git history); the rows use
`RowTemplate`.
-/
noncomputable section
namespace PMFermionConstants.BoundaryCredits
open PMElementaryParticles
open Finset PMSubstrate PMSubstrate.E8Values SectorCurrency SupportDimension
open CorrectionsII PersistenceMechanics

theorem P3_fresh_two : earliest 2=boundaries := by decide +kernel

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

end PMFermionConstants.BoundaryCredits
