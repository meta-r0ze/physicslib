import PMFermionConstants.CorrectionsII
import PMKAutomaton.WallRestPhase
/-!
# Subsystem C: Protocol pricing and the boundary phase

`DynamicalPricing`: Protocol merges equivalent attempts, so its saving is the merged structural part
of the baseline. `SplitPricing`, `split_merges`, `split_nets`: a split booking (inclusion in the
parts, saving in the owning whole) merges to `DynamicalPricing`. `GaussBonnet`,
`SpinHalfHolonomy`, `DegreeOneBoundaryCovering`: the boundary phase of a spin-half record over an
owned sphere is `pi chi` (`boundary_phase`, `spherical_phase`). `covering_requires_two`: a cover
needs two boundary points (`CoveringSupportIdentification`).
-/
noncomputable section
namespace PMFermionConstants.CorrectionsII
open PMElementaryParticles
open Finset PMSubstrate PMSubstrate.E8Values SectorCurrency SupportDimension
open PersistenceMechanics PMSubstrate.ImpedanceTerms

/-- [Named pricing contract] Structural phase is included once in the
uncoordinated baseline and saved once; only dynamical phase remains priced. -/
def DynamicalPricing (dynamic structural : ℝ) (entry : LedgerSigns.Entry) : Prop :=
 entry.provision=dynamic+structural ∧ entry.saving=structural

/-- [Named split pricing] `DynamicalPricing` across two levels: the structural phase is included
in the parts' entry (the records that cover) and saved in the whole's entry (the composite that owns
the path, `BoundaryHolonomyOwnsPath`). -/
def SplitPricing (dPart dWhole structural : ℝ) (part whole : LedgerSigns.Entry) : Prop :=
 part.provision=dPart+structural ∧ part.saving=0 ∧ whole.provision=dWhole ∧ whole.saving=structural

/-- Two entries booked as one. -/
def mergeEntries (a b : LedgerSigns.Entry) : LedgerSigns.Entry :=
 ⟨a.provision+b.provision,a.saving+b.saving,add_nonneg a.provision_nonneg b.provision_nonneg,
  add_nonneg a.saving_nonneg b.saving_nonneg⟩

/-- **Split pricing is `DynamicalPricing` of the merged ledger**: the structural phase is still
included once and saved once. -/
theorem split_merges {dP dW g : ℝ} {part whole : LedgerSigns.Entry}
 (h : SplitPricing dP dW g part whole) : DynamicalPricing (dP+dW) g (mergeEntries part whole) := by
 obtain ⟨h1,h2,h3,h4⟩ := h
 unfold DynamicalPricing
 refine ⟨?_,?_⟩ <;> simp only [mergeEntries,h1,h2,h3,h4] <;> ring

/-- The parts carry the structural phase; the whole saves it. -/
theorem split_nets {dP dW g : ℝ} {part whole : LedgerSigns.Entry}
 (h : SplitPricing dP dW g part whole) : part.net=dP+g ∧ whole.net=dW-g := by
 obtain ⟨h1,h2,h3,h4⟩ := h
 exact ⟨by simp [LedgerSigns.Entry.net,h1,h2],by simp [LedgerSigns.Entry.net,h3,h4]⟩

/-- [Named Gauss-Bonnet identification] Curvature of the supplied closed
surface. This equation alone is not a covering or its dimension theorem. -/
def GaussBonnet (surface : ClosedSurface) (curvature : ℝ) : Prop :=
 curvature=2*Real.pi*(surface.euler:ℝ)

def SpinHalfHolonomy (solidAngle phase : ℝ) : Prop := phase=solidAngle/2

/-- [Named covering identification] No Gauss map or embedding is inferred
from a finite cone or Euler count. -/
def DegreeOneBoundaryCovering (degree : ℤ) (solidAngle curvature : ℝ) : Prop :=
 degree=1 ∧ solidAngle=curvature

theorem boundary_phase {surface : ClosedSurface} {curvature angle phase : ℝ} {degree : ℤ}
 (hg : GaussBonnet surface curvature) (hc : DegreeOneBoundaryCovering degree angle curvature)
 (hs : SpinHalfHolonomy angle phase) : phase=Real.pi*(surface.euler:ℝ) := by
 rw [hs,hc.2,hg]
 ring

theorem spherical_phase {surface : ClosedSurface} {curvature angle phase : ℝ} {degree : ℤ}
 (hb : Derived.BoundaryPostulate surface) (hg : GaussBonnet surface curvature)
 (hc : DegreeOneBoundaryCovering degree angle curvature) (hs : SpinHalfHolonomy angle phase) :
 phase=Real.pi*(chi:ℝ) := by
 rw [boundary_phase hg hc hs,(Derived.boundary_sphere hb).2,chi_eq]
 norm_num

/-- [Named support link] An actual boundary covering uses a boundary
coordinate of the admitted restoration record. Scalar phase data do not say so. -/
def CoveringSupportIdentification (cover : ℕ → Prop) (increment : Increment) : Prop :=
 ∀ n,cover n → ∃ c∈increment n,kind c=.boundary

theorem covering_requires_two {cover : ℕ → Prop} {increment : Increment}
 {held : ℕ → ℕ} {surface : ℕ → Option ClosedSurface}
 (hi : CoveringSupportIdentification cover increment)
 (hr : SupportRule geometricDimension held surface increment) {n : ℕ} (hc : cover n) :
 2≤held n ∧ (surface n).isSome=true := by
 obtain ⟨c,hm,hk⟩ := hi n hc
 exact ⟨((hr n c hm).2 hk).2,((hr n c hm).2 hk).1⟩

end PMFermionConstants.CorrectionsII
