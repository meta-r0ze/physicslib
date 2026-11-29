import PMAction.GeneratorConstraints
import PMElementaryParticles.TrialityWalk

/-!
# The aligned root and breaker inputs to the upstream generator interface

This adapter certifies the existing 24 spacetime roots and the two retained
key relations. The clock key is read from cu. The reference key is read from
the existing referenceWeight. Neither is chosen by a fitted particle value.
The nonzero keys map injectively to clock, reference and neither.

A finite region, certified invariant configuration data, a unitary symmetry
representation and charge operator remain supplied. This is not a selected
physical covariance representation, periodic particle or action functional.
The upstream template and its selection diagnostics do not import EP.
-/
noncomputable section
namespace PMElementaryParticles.GeneratorConstraintBoundary
open Matrix PMAction.GeneratorConstraints PMAction.ConcreteFermion
open PMKAutomaton.ClockRing PMKAutomaton.ClockAlignment PMKAutomaton.ClockSymmetry

/-- Relation to the two existing retained keys, not a particle identity. -/
def relation (k : ZMod 2 × ZMod 2) : BreakerRelation :=
  if k = glueKey PMSubstrate.ClockPlane.cu then .clock
  else if k = internalClass TrialityWalk.referenceWeight then .reference else .neither

theorem relation_table : ∀ g : Fin 3,
    relation (GluedExcursions.generationAt g).val =
      (![BreakerRelation.clock, .reference, .neither] : Fin 3 → BreakerRelation) g := by
  decide +kernel

theorem relation_injective_nonzero : ∀ k l : ZMod 2 × ZMod 2,
    k ≠ 0 → l ≠ 0 → relation k = relation l → k = l := by decide +kernel

theorem aligned_roots_norm : ∀ r ∈ spacetimeRoots.toFinset,
    PMSubstrate.Lattices.pairing r r = 2 := by
  intro r hr
  exact rootList_roots r (List.mem_filter.mp (List.mem_toFinset.mp hr)).1

theorem aligned_root_counts :
    spacetimeRoots.toFinset.card = 24 ∧
    PMKAutomaton.ClockTickWeights.forwardRoots.toFinset.card = 6 ∧
    PMKAutomaton.ClockTickWeights.backwardRoots.toFinset.card = 6 ∧
    sliceRoots.toFinset.card = 12 := by decide +kernel

/-- The existing roots supply the sector-preservation clause of the template. -/
theorem root_sector_law {X : Type*} (position : X → V) (x y : X)
    (hr : position y - position x ∈ spacetimeRoots.toFinset) :
    relation (glueKey (position x)) = relation (glueKey (position y)) := by
  have hk := glueKey_add (position y - position x) (position x)
  rw [sub_add_cancel, sector_root_keys.1 _ (List.mem_toFinset.mp hr), zero_add] at hk
  exact congrArg relation hk.symm

/-- Full glue-key conservation follows from root support. The certified
finite symmetry/frame data remain supplied, not a newly selected action. -/
theorem preserves_generation {X I B G : Type*} [Fintype X] [DecidableEq X]
    [Fintype I] [DecidableEq I] [Monoid G]
    (D : Data X I B G) (hroots : D.roots = spacetimeRoots.toFinset)
    (A : Coefficients D) (x y : X)
    (hne : glueKey (D.position x) ≠ glueKey (D.position y)) (i j : I) :
    assemble D A (x,i) (y,j) = 0 := by
  apply assembled_local _ _ x y i j
  rintro (rfl | hr)
  · exact hne rfl
  · have hk := glueKey_add (D.position y - D.position x) (D.position x)
    rw [hroots] at hr
    rw [sub_add_cancel, sector_root_keys.1 _ (List.mem_toFinset.mp hr), zero_add] at hk
    exact hne hk.symm

end PMElementaryParticles.GeneratorConstraintBoundary
