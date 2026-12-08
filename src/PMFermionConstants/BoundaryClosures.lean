import PMFermionConstants.BoundaryProtocol
import PMConstants.PersistenceClosures
/-!
# The Governor price at minimal provision

`MinimalRegulation`: the provision is the required set (Economy). Then every viable restriction
keeps all services (`required_restriction_is_identity`), so the Governor saves nothing:
`governor_zero` (the `governor` coefficient).
-/
noncomputable section
namespace PMFermionConstants.BoundaryClosures
open PMElementaryParticles
open Finset PMSubstrate PMSubstrate.E8Values SectorCurrency
open SupportDimension CorrectionsII BoundaryCredits PersistenceMechanics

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

end PMFermionConstants.BoundaryClosures
