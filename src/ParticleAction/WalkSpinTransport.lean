import ParticleAction.WalkCovariance
import ParticleSubstrate.AlignedSpinLift
import E8Action.IsometricDynamics

/-!
# The fixed-root obstruction under the spin action

The old vector-permutation counterexample remains true. It uses the vector
carrier action. The constructed spacetime spin action is a different action
on amplitudes. The same internal reflection is trivial on spacetime, so its
spin implementer is scalar and commutes with every Clifford link.

The existing odd-carrier isometry transports a unitary spin action to the
native carrier amplitude space, with identity on its unobserved complement.
This is not equality to the geometric permutation of carrier labels. No
physical generator, sector boundary or new physical premise is selected.
-/
noncomputable section
namespace ParticleAction.WalkSpinTransport
open Matrix E8Action
open ParticleSubstrate.ClockRing ParticleSubstrate.ClockSymmetry ParticleSubstrate.AlignedSpinLift
open E8Action.ConcreteFermion

/-- A certificate in integer geometry; the internal reflection has no spacetime component. -/
theorem internal_coordinates : ∀ (b : Fin 8) (i : Fin 4),
    chart (WalkCovariance.internalSwap.val.val (ParticleSubstrate.ClockSymmetry.basis b)) ⟨i.val,by omega⟩=
      chart (ParticleSubstrate.ClockSymmetry.basis b) ⟨i.val,by omega⟩ := by decide +kernel

theorem internal_clifford_basis (b : Fin 8) :
    ParticleSubstrate.AlignedSpinLift.clifford (WalkCovariance.internalSwap.val.val (ParticleSubstrate.ClockSymmetry.basis b))=
      ParticleSubstrate.AlignedSpinLift.clifford (ParticleSubstrate.ClockSymmetry.basis b) := by
  have hs (j : Fin 3) := internal_coordinates b (⟨j.val+1,by omega⟩ : Fin 4)
  have h0 : chart (WalkCovariance.internalSwap.val.val (ParticleSubstrate.ClockSymmetry.basis b)) 0=
      chart (ParticleSubstrate.ClockSymmetry.basis b) 0 := internal_coordinates b 0
  simp only [ParticleSubstrate.AlignedSpinLift.clifford,h0,hs]

theorem internal_clifford (z : V) :
    ParticleSubstrate.AlignedSpinLift.clifford (WalkCovariance.internalSwap.val.val z)=ParticleSubstrate.AlignedSpinLift.clifford z := by
  rw [← ParticleSubstrate.ClockSymmetry.basis_sum z]
  simp only [map_sum,map_smul,clifford_sum,clifford_smul,internal_clifford_basis]

/-- The fixed-root reflection now satisfies every link commutator. -/
theorem fixed_root_resolved (A : Spin) :
    (spin (includePositive WalkCovariance.internalSwap)).val*A=
      A*(spin (includePositive WalkCovariance.internalSwap)).val := by
  let U := spin (includePositive WalkCovariance.internalSwap)
  have hu : Implements 1 U.val := by
    intro z
    have h := spin_implements (includePositive WalkCovariance.internalSwap) z
    change U.val*ParticleSubstrate.AlignedSpinLift.clifford z=
      ParticleSubstrate.AlignedSpinLift.clifford (WalkCovariance.internalSwap.val.val z)*U.val at h
    rw [internal_clifford] at h
    exact h
  obtain ⟨z,hz⟩ := kernel_scalar U.val hu
  change U.val*A=A*U.val
  rw [hz]
  simp

/-- The existing odd-carrier isometry gives a unitary lift on actual label amplitudes. -/
def carrierLift (c : Fin 3) (U : unitary Spin) :=
  IsometricDynamics.extend (CarrierParity.embedding c) U.val

theorem carrierLift_unitary (c : Fin 3) (U : unitary Spin) :
    carrierLift c U ∈ unitary _ :=
  IsometricDynamics.unitary _ (CarrierParity.isometry c) _ U.property

theorem carrierLift_intertwining (c : Fin 3) (U : unitary Spin) :
    carrierLift c U*CarrierParity.embedding c=CarrierParity.embedding c*U.val :=
  IsometricDynamics.intertwining _ (CarrierParity.isometry c) _

/-- Spin multiplication transports exactly; projective phases are read on the odd subspace. -/
theorem carrierLift_mul (c : Fin 3) (U V : unitary Spin) :
    carrierLift c (U*V)=carrierLift c U*carrierLift c V :=
  IsometricDynamics.extend_mul _ (CarrierParity.isometry c) _ _


/-- A full vector rotation closes, while the corresponding chosen spin word is negative identity. -/
theorem vector_rotation_word : wordElement [0,2,0,2]=1 := by
  apply Subtype.ext
  apply Subtype.ext
  apply LinearEquiv.ext
  intro z
  have hc : ∀ i, frameAxes false (wordFrames [0,2,0,2]).1
      (wordFrames [0,2,0,2]).2 i=axis i := by decide +kernel
  have he := linear_ext_axes
    (f := (wordElement [0,2,0,2]).val.val.toLinearMap) (g := LinearMap.id)
    (fun i => by change (wordElement [0,2,0,2]).val.val (axis i)=axis i
                 rw [word_axes_action]; exact hc i)
  exact congrArg (fun f : V →ₗ[ℤ] V => f z) he

set_option maxHeartbeats 2000000 in
theorem lift_pair : generatorMatrix 0*generatorMatrix 2=alpha 0*alpha 1 := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ)^2=2 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hsi : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)^2=(1/2 : ℂ) := by
    rw [inv_pow,hs]; norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [generatorMatrix,normal,PinAction.reflection,PinAction.spatial,
      ConcreteFermion.beta,gamma,alpha,Matrix.mul_apply,Fin.sum_univ_three,Fin.sum_univ_four] <;>
    (try ring_nf) <;> simp [hsi,Complex.I_sq] <;> ring

theorem spin_rotation_word : wordMatrix [0,2,0,2]= -(1 : Spin) := by
  change generatorMatrix 0*(generatorMatrix 2*(generatorMatrix 0*(generatorMatrix 2*1)))= -1
  rw [mul_one]
  have he : generatorMatrix 0*(generatorMatrix 2*(generatorMatrix 0*generatorMatrix 2))=
      (generatorMatrix 0*generatorMatrix 2)*(generatorMatrix 0*generatorMatrix 2) := by noncomm_ring
  rw [he,lift_pair]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [alpha,Matrix.mul_apply,Fin.sum_univ_four]

/-- Repeating this specified rotation loop twice returns the spin vector. It says nothing about ticks. -/
theorem spin_rotation_twice :
    wordMatrix [0,2,0,2]*wordMatrix [0,2,0,2]=(1 : Spin) := by
  rw [spin_rotation_word]
  simp

/-- The sign at one rotation is nontrivial on every nonzero amplitude vector. -/
theorem spin_rotation_not_return (v : Fin 4 → ℂ) (hv : v ≠ 0) :
    wordMatrix [0,2,0,2]*ᵥv ≠ v := by
  rw [spin_rotation_word]
  intro h
  apply hv
  funext i
  have he := congrFun h i
  simp only [neg_mulVec,one_mulVec,Pi.neg_apply] at he
  change v i=0
  linear_combination (-1/2 : ℂ)*he

end ParticleAction.WalkSpinTransport
