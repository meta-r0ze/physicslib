import PMFermionConstants.CorrectionsToll
/-!
# Subsystem C: reflection legs and the per-leg Toll

`LegActivation`, `RestorationByLeg`: a leg exists only to restore a coordinate, by reflection.
`complete_of_persistence`: persistence activates every restoring leg. `toll`: the reflected
bounce cost of `L` legs at coupling `a`; `toll_formula`: `L a / (1 - a)`.
-/
noncomputable section
namespace PMFermionConstants.CorrectionsII
open PMElementaryParticles
open Finset PMSubstrate PMSubstrate.E8Values SectorCurrency SupportDimension
open PMConstants.RegulatoryLabels

/-- Current support, including retained coordinates. This is not fresh(n). -/
def restored (n : ℕ) : Finset Coordinate :=
 RegulationForcing.eligible geometricDimension id n\channels

/-- [Named only-if law] A reflecting leg must restore this coordinate. -/
def LegActivation {C : Type*} (support active : ℕ → Finset C) : Prop :=
 ∀ n,active n⊆support n

/-- Exact counts require all restored legs to activate. Not a consequence of the
only-if law alone; `complete_of_persistence` derives it with persistence. -/
def CompleteLegActivation {C : Type*} (support active : ℕ → Finset C) : Prop :=
 ∀ n,active n=support n

/-- [Named interface identification] At the C interface a restored coordinate is
restored by a reflecting leg. Reading of PM-3 System 5 (the interface stabilizes the
boundary) with Rule 3 (the interface handles load only by transmission or reflection). -/
def RestorationByLeg {C : Type*} (restoredBy active : ℕ → Finset C) : Prop :=
 ∀ n,restoredBy n⊆active n

/-- **Persistence forces complete activation.** The only-if law, the persistence
requirement that every support coordinate is restored (`TierPersistence`), and
restoration by reflection give the converse. A missing leg is a missing restoration. -/
theorem complete_of_persistence {C : Type*} {support restoredBy active : ℕ → Finset C}
 (hl : LegActivation support active) (hp : ∀ n,support n⊆restoredBy n)
 (hr : RestorationByLeg restoredBy active) : CompleteLegActivation support active :=
 fun n => Finset.Subset.antisymm (hl n) ((hp n).trans (hr n))

/-- Same canonical reflected-load conversion, now with active leg count. -/
def toll (legs : ℕ) (a : ℝ) : ℝ := (reflectedCost ⟨1⟩ ⟨a⟩ legs).amount

theorem toll_formula (legs : ℕ) (a : ℝ) : toll legs a=(legs:ℝ)*a/(1-a) := by
 simp [toll,reflectedCost]

end PMFermionConstants.CorrectionsII
