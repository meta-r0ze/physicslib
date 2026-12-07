import PMAction.SplitGenerator
import PMAction.Execution.ModeRecord

/-!
# The ordered tick and the record's update agree to first order

A record's update is `exp(-i tau H)` (`ModeRecord.modeUpdate`). KA's tick is an ordered product: the
on-site coin and the three direction rotations (`WilsonSplit.momentumUpdate`). Both start at the
identity, and both have derivative `-i H(k)` at `tau = 0` (`WilsonSplit.momentumUpdate_deriv`,
`modeUpdate_deriv`), with `H(k)` the Wilson-detuned domain-wall Hamiltonian (`tick_first_order`): the
ordered tick is the record's update to first order in the tick. This is the first-order (Lie–Trotter) statement; a bound on the second-order remainder
(the commutators of the factors) is not proved here.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace PMAction.Execution.TickSplit
open Matrix ConcreteFermion NormedSpace
open scoped Matrix.Norms.Operator
local instance {n : Type*} [Fintype n] : TopologicalSpace (Matrix n n ℂ) :=
  (Matrix.linftyOpNormedAddCommGroup : NormedAddCommGroup (Matrix n n ℂ)).toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

/-- The record's update has derivative `-i H` at `tau = 0`. -/
theorem modeUpdate_deriv (H : Matrix Sites Sites ℂ) :
    HasDerivAt (ModeRecord.modeUpdate H) ((-Complex.I) • H) (0 : ℝ) := by
  have he : ModeRecord.modeUpdate H = fun τ : ℝ => exp (τ • ((-Complex.I) • H)) := by
    funext τ
    unfold ModeRecord.modeUpdate
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
    apply congrArg exp
    have hc : (-Complex.I) * (τ : ℂ) = (τ : ℂ) * (-Complex.I) := mul_comm _ _
    exact congrArg (fun c : ℂ => c • H) hc
  rw [he]
  have h := hasDerivAt_exp_smul_const ((-Complex.I) • H) (0 : ℝ)
  simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using h

/-- **The ordered tick is the record's update to first order**: both have the same derivative
`-i H(k)` at `tau = 0`. -/
theorem tick_first_order (k : Fin 3 → ℝ) :
    HasDerivAt (WilsonSplit.momentumUpdate k)
        ((-Complex.I) • hamiltonian k (DomainWallSpectrum.wilson k)) (0 : ℝ) ∧
      HasDerivAt (ModeRecord.modeUpdate (hamiltonian k (DomainWallSpectrum.wilson k)))
        ((-Complex.I) • hamiltonian k (DomainWallSpectrum.wilson k)) (0 : ℝ) :=
  ⟨WilsonSplit.momentumUpdate_deriv k, modeUpdate_deriv _⟩

/-- Both start at the identity. -/
theorem tick_at_zero (k : Fin 3 → ℝ) :
    WilsonSplit.momentumUpdate k 0 = 1 ∧
      ModeRecord.modeUpdate (hamiltonian k (DomainWallSpectrum.wilson k)) 0 = 1 := by
  refine ⟨WilsonSplit.momentumUpdate_zero k, ?_⟩
  simp [ModeRecord.modeUpdate]

end PMAction.Execution.TickSplit
