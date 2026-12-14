import ParticleSubstrate.SpinRootFamily
import E8Action.WallRest

/-!
# The E8 spin cover acting on the shared domain-wall Hamiltonian

E8Action.WallRest owns the generic block covariance, locking operator,
projector-supported directed hop and mass spectrum. This module only proves
that the existing PositiveCover implements that block action, transforms
the actual clock Clifford coordinates, and preserves locking. At zero
momentum its positive-cover action commutes with the supplied Hamiltonian.
The reversing group's beta action needs its separate physical test.
-/
noncomputable section
namespace ParticleSubstrate.GradedWalls
open Matrix E8Action ConcreteFermion AlignedSpinLift ClockSymmetry WallRest

theorem graded_preserves_locking (p : PositiveCover) :
    (gradedDoubled p).val*locking = locking*(gradedDoubled p).val := by
  have hu := chiralityGrade_spec p
  change gradedMatrix (chiralityGrade p) p.val.2.val*locking =
    locking*gradedMatrix (chiralityGrade p) p.val.2.val
  cases h : chiralityGrade p <;> simp [HasGrade, h, gradeSign] at hu <;>
    simp [gradedMatrix, locking, fromBlocks_multiply, hu]

theorem cover_hamiltonian_covariant (p : PositiveCover) (K : Spin) (delta : ℝ) :
    (gradedDoubled p).val * DomainWallSpectrum.H K beta gamma delta =
      DomainWallSpectrum.H (p.val.2.val*K*p.val.2.valᴴ) beta gamma delta * (gradedDoubled p).val := by
  apply hamiltonian_covariant
  · have h : p.val.2.valᴴ*p.val.2.val = 1 := p.val.2.property.1
    simp [Matrix.mul_assoc, h]
  · exact cover_fixes_beta p
  · exact chiralityGrade_spec p


/-- Actual clock geometry, not just a freely renamed momentum matrix. -/
theorem geometric_covariance (p : PositiveCover) (z : E8Action.ClockRing.V) (delta : ℝ) :
    (gradedDoubled p).val * DomainWallSpectrum.H (clifford z) beta gamma delta =
      DomainWallSpectrum.H (clifford (p.val.1.val.val z)) beta gamma delta * (gradedDoubled p).val := by
  apply hamiltonian_covariant
  · exact p.property z
  · exact cover_fixes_beta p
  · exact chiralityGrade_spec p

/-- At zero momentum the graded positive-cover action is an exact symmetry. -/
theorem rest_covariant (p : PositiveCover) (delta : ℝ) :
    (gradedDoubled p).val * hamiltonian 0 delta = hamiltonian 0 delta * (gradedDoubled p).val := by
  simpa [hamiltonian, DomainWallSpectrum.momentum] using cover_hamiltonian_covariant p 0 delta

end ParticleSubstrate.GradedWalls
