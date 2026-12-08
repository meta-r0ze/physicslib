import PMFermionConstants.RegulationConsequences
/-!
# Nested cone events

`zeroEmbed`, `zeroEmbed_injective`, `cone_events_nested`: a lower cone's events embed at `x = 0`
into the next cone, so nested work is counted once.
-/
noncomputable section
namespace PMFermionConstants.RegulationForcing
open PMElementaryParticles
open Finset PersistenceMechanics PMSubstrate
open PMSubstrate.PersistencePremises.CausalCones

section Cones
set_option backward.isDefEq.respectTransparency false

def zeroEmbed (k : ℕ) (p : ℕ × Coordinates k) : ℕ × Coordinates (k+1) := (p.1,(0,p.2))

theorem zeroEmbed_injective (k : ℕ) : Function.Injective (zeroEmbed k) := by
 intro a b h
 unfold zeroEmbed at h
 exact Prod.ext
   (congrArg (fun p : ℕ × Coordinates (k+1) => p.1) h)
   (congrArg (fun p : ℕ × Coordinates (k+1) => p.2.2) h)

/-- The lower cone's events, in the common ambient coordinate space. -/
theorem cone_events_nested (shape : Shape) (k period : ℕ) :
 (cone shape k period).image (zeroEmbed k)⊆cone shape (k+1) period := by
 intro p hp
 obtain ⟨⟨t,x⟩,hx,rfl⟩ := mem_image.1 hp
 have h := (mem_cone shape k period t x).1 hx
 apply (mem_cone shape (k+1) period t (0,x)).2
 refine ⟨h.1,?_⟩
 cases shape <;> simpa [radius] using h.2

end Cones

section Ledger
variable {Site : Type*} [DecidableEq Site]
 (c : PMFermionConstants.SectorMap.ReferenceCost Site) (old new : Finset Site)

end Ledger

end PMFermionConstants.RegulationForcing
