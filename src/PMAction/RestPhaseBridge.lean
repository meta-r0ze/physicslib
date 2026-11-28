import PMAction.TwoStreamDispersion
import PMAction.NativeDetuning
import PMAction.VacuumIteration
import PMSubstrate.OccupancyCost
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Existing lazy-transfer, phase and occupancy links

RootTransferPhase.heat_matches matches exp(-H) to TWO classical ticks.
Per original tick the uncentered generator is r*1-r*P: eigenvalues 0 and
2r. Centering gives the pair positive r and negative r, a half-gap. No theorem identifies that centering
with the vacuum-relative energy of a physical particle sector.
The centered phase rate per ORIGINAL tick is gap(p)/4, not gap(p)/2.
For 0 <= p < 1/2 it differs from the classical turn probability p by at
most 2 p^2/(1-2p). Their ratio tends to one. Occupancy uses an expectation
of integer event footprints; no real event count or free residual is added.

This is the classical transfer / coherent generator bridge already selected
by heat_matches. It does not say the coherent Born flip probability equals p.
TwoStreamDispersion.born_ratio_zero excludes that replacement. A coherent
unmeasured history is not a classical turn-count distribution in this API.

The exact exponential of the existing Wilson Hamiltonian conserves that
Hamiltonian. This does not identify the generator of the FINITE split step
with its derivative at zero. The aligned-root and physical-charge sector
transports remain open. Neither a positive minimum electron sector energy
nor a dependence of detuning on species is selected here.
-/
noncomputable section
namespace PMAction.RestPhaseBridge
open Matrix PMAction Filter Topology

/-- Half the two-tick centered gap: per original classical tick. -/
def centeredRate (p : ℝ) : ℝ := RootTransferPhase.gap p/4

lemma centered_rate_formula (p : ℝ) : centeredRate p = -Real.log (1-2*p)/2 := by
  simp [centeredRate,RootTransferPhase.gap,RootTransferPhase.residual]
  ring

/-- Original-tick Hamiltonian, including the scalar part which centering removes. -/
theorem tick_generator_split {n : Type*} [Fintype n] [DecidableEq n]
    (e : Equiv.Perm n) (p : ℝ) :
    (1/2 : ℂ) • RootTransferPhase.generator e p =
      (centeredRate p : ℂ) • (1 : Matrix n n ℂ) -
        (centeredRate p : ℂ) • e.permMatrix ℂ := by
  rw [NativeDetuning.generator_split,smul_sub,smul_smul,smul_smul]
  have h : (1/2 : ℂ)*((RootTransferPhase.gap p/2 : ℝ) : ℂ) = (centeredRate p : ℂ) := by
    unfold centeredRate
    push_cast
    ring
  rw [h]

/- The same existing native phase, with TWO-TICK time converted explicitly. -/
open scoped Matrix.Norms.Operator in
theorem frame_phase {n : Type*} [Fintype n] [DecidableEq n]
    (e : Equiv.Perm n) (he : Function.Involutive e) (p : ℝ) (N : ℕ) :
    RootTransferPhase.phase e p ((N : ℝ)/2) =
      Complex.exp (-(N*centeredRate p : ℝ)*Complex.I) •
        LocalUnitary.rotation (e.permMatrix ℂ) (N*centeredRate p) := by
  rw [RootTransferPhase.phase_formula e he]
  have hs : RootTransferPhase.gap p*((N : ℝ)/2) = 2*(N*centeredRate p) := by
    unfold centeredRate; ring
  rw [hs]
  exact InvolutionSpectral.phase_rotation _ _

/-- Mean cost of one existing lazy-transfer attempt, not a fractional count. -/
def meanEventCost (p : ℝ) : ℝ :=
  p*PMSubstrate.OccupancyCost.cost { events := 1 } +
    (1-p)*PMSubstrate.OccupancyCost.cost {}

theorem mean_event_cost (p : ℝ) : meanEventCost p = p := by
  simp [meanEventCost,PMSubstrate.OccupancyCost.cost]

/-- The existing transfer on the two direction ports, with no added dynamics. -/
def directionExchange : Equiv.Perm TwoStreamDispersion.Directions := Equiv.sumComm Unit Unit

theorem direction_exchange_matrix : directionExchange.permMatrix ℂ = TwoStreamDispersion.flip := by
  ext (i | i) (j | j) <;> cases i <;> cases j <;>
    simp [directionExchange,Equiv.Perm.permMatrix,PEquiv.toMatrix_apply,TwoStreamDispersion.flip]

/- The SAME existing local phase, not a separately chosen two-stream coin. -/
open scoped Matrix.Norms.Operator in
theorem original_tick_encounter (p : ℝ) :
    RootTransferPhase.phase directionExchange p (1/2) =
      TwoStreamDispersion.encounter (-2*centeredRate p) := by
  have he : Function.Involutive directionExchange := by intro d; cases d <;> rfl
  have hf := frame_phase directionExchange he p 1
  simp only [Nat.cast_one,one_mul,direction_exchange_matrix] at hf
  rw [hf,TwoStreamDispersion.encounter_rotation]
  have ha : -2*centeredRate p/2 = -centeredRate p := by ring
  rw [ha,neg_neg]
  simp only [Complex.ofReal_neg]

theorem classical_flip_weight (p : ℝ) :
    RootTransfer.transfer directionExchange p (.inr ()) (.inl ()) = meanEventCost p := by
  rw [mean_event_cost]
  simp [RootTransfer.transfer,directionExchange,Equiv.Perm.permMatrix,PEquiv.toMatrix_apply]

/-- Accumulated reversal reward of this existing Markov transfer. -/
def classicalTurns (p : ℝ) : ℕ → TwoStreamDispersion.Directions → ℝ
  | 0,_ => 0
  | N+1,d => ∑ next, RootTransfer.transfer directionExchange p next d *
      ((if next = d then 0 else 1)+classicalTurns p N next)

theorem classical_turns (p : ℝ) (N : ℕ) : ∀ d, classicalTurns p N d = N*meanEventCost p := by
  induction N with
  | zero => intro d; simp [classicalTurns]
  | succ N ih =>
    intro d
    simp only [classicalTurns,ih,mean_event_cost,Nat.cast_add,Nat.cast_one]
    cases d <;> simp [Fintype.sum_sum_type,RootTransfer.transfer,directionExchange,
      Equiv.Perm.permMatrix,PEquiv.toMatrix_apply] <;> ring

/-- Exact quantitative classical Kac limit, before phase wrapping. -/
theorem kac_error (p : ℝ) (_hp : 0 ≤ p) (hp1 : p < 1/2) :
    0 ≤ centeredRate p-meanEventCost p ∧
      centeredRate p-meanEventCost p ≤ 2*p^2/(1-2*p) := by
  rw [mean_event_cost,centered_rate_formula]
  have hx : 0 < 1-2*p := by linarith
  have hlo := Real.log_le_sub_one_of_pos hx
  have hhi := Real.one_sub_inv_le_log_of_pos hx
  have hi : (1-2*p)⁻¹-1 = 2*p/(1-2*p) := by field_simp; ring
  have hu : -Real.log (1-2*p)/2 ≤ p/(1-2*p) := by
    rw [mul_div_assoc] at hi
    linarith [hhi,hi]
  refine ⟨by linarith,?_⟩
  calc
    _ ≤ p/(1-2*p)-p := sub_le_sub_right hu p
    _ = (p-p*(1-2*p))/(1-2*p) := by
      rw [sub_div,mul_div_cancel_right₀ p hx.ne']
    _ = 2*p^2/(1-2*p) := by congr 1; ring

theorem frame_kac_error (p : ℝ) (hp : 0 ≤ p) (hp1 : p < 1/2) (N : ℕ) :
    0 ≤ N*centeredRate p-N*meanEventCost p ∧
      N*centeredRate p-N*meanEventCost p ≤ N*(2*p^2/(1-2*p)) := by
  have h := kac_error p hp hp1
  have hn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  constructor <;> nlinarith [mul_nonneg hn h.1,mul_le_mul_of_nonneg_left h.2 hn]

theorem classical_kac_ratio :
    Tendsto (fun p : ℝ => centeredRate p/p) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
  have ha : HasDerivAt (fun p : ℝ => 1-2*p) (-2) 0 := by
    convert (hasDerivAt_const 0 (1 : ℝ)).sub ((hasDerivAt_id (0 : ℝ)).const_mul 2) using 1 <;> first | rfl | norm_num
  have hl : HasDerivAt (fun p : ℝ => Real.log (1-2*p)) (-2) 0 := by
    convert (Real.hasDerivAt_log (by norm_num : (1-2*(0 : ℝ)) ≠ 0)).comp 0 ha using 1 <;> first | rfl | norm_num
  have hr : HasDerivAt centeredRate 1 0 := by
    convert hl.div_const (-2) using 1
    · funext p; rw [centered_rate_formula]; ring
    · norm_num
  have hs := hr.tendsto_slope_zero
  simpa [centered_rate_formula,div_eq_mul_inv,mul_comm] using hs

section Conservation
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Any admitted observable commuting with a unitary is exactly conserved. -/
theorem conserved_form (U A : Matrix n n ℂ) (hu : Uᴴ*U=1) (ha : A*U=U*A)
    (psi : n → ℂ) :
    star (U*ᵥpsi) ⬝ᵥ (A*ᵥ(U*ᵥpsi)) = star psi ⬝ᵥ (A*ᵥpsi) := by
  have he : A*ᵥ(U*ᵥpsi) = U*ᵥ(A*ᵥpsi) := by
    rw [mulVec_mulVec,ha,← mulVec_mulVec]
  rw [he,star_mulVec,dotProduct_mulVec,vecMul_vecMul,hu,vecMul_one]

end Conservation

open scoped Matrix.Norms.L2Operator in
theorem exact_generator_commutes (k : Fin 3 → ℝ) (t : ℝ) :
    ConcreteFermion.hamiltonian k (DomainWallSpectrum.wilson k)*VacuumIteration.exactStep k t =
      VacuumIteration.exactStep k t*ConcreteFermion.hamiltonian k (DomainWallSpectrum.wilson k) := by
  let H := ConcreteFermion.hamiltonian k (DomainWallSpectrum.wilson k)
  change Commute H (NormedSpace.exp (t • ((-Complex.I) • H)))
  have hc : Commute H (t • ((-Complex.I) • H)) := by
    show H*(t • ((-Complex.I) • H)) = (t • ((-Complex.I) • H))*H
    simp
  exact hc.exp_right

open scoped Matrix.Norms.L2Operator in
theorem exact_energy_conserved (k : Fin 3 → ℝ) (t : ℝ)
    (psi : ConcreteFermion.Sites → ℂ) :
    star (VacuumIteration.exactStep k t*ᵥpsi) ⬝ᵥ
      (ConcreteFermion.hamiltonian k (DomainWallSpectrum.wilson k)*ᵥ
        (VacuumIteration.exactStep k t*ᵥpsi)) =
      star psi ⬝ᵥ (ConcreteFermion.hamiltonian k (DomainWallSpectrum.wilson k)*ᵥpsi) :=
  conserved_form _ _ (VacuumIteration.exact_unitary k t).1 (exact_generator_commutes k t) psi

/-- Changing the energy unit is definitional, once a nonzero reference is given.
No reference sector or positive minimum is asserted to exist. -/
theorem unit_normalization (reference : ℝ) (h : reference ≠ 0) : reference/reference = 1 := div_self h

/-- Free detuning has no finite Hamiltonian rest-gap ceiling. Floquet phase
bounds do not bound this generator energy in a fixed time unit. -/
theorem unbounded_detuning_gap (M : ℝ) : ∃ delta, M < DetuningGap.lightGap delta := by
  refine ⟨|M|+1,?_⟩
  have hg := DetuningGap.gap_le (|M|+1)
  have hr := DetuningGap.gap_relation (|M|+1)
  have ha := le_abs_self M
  have hb := abs_nonneg M
  by_contra h
  have hm : DetuningGap.lightGap (|M|+1) ≤ M := le_of_not_gt h
  nlinarith

/-- No smallest positive gap is selected in the unconstrained detuning family. -/
theorem arbitrarily_small_positive_gap (eps : ℝ) (he : 0 < eps) :
    ∃ delta, 0 < DetuningGap.lightGap delta ∧ DetuningGap.lightGap delta < eps := by
  let delta := Real.sqrt eps/2
  have hs := Real.sq_sqrt he.le
  have hd : delta^2 = eps/4 := by dsimp [delta]; nlinarith
  have hg := DetuningGap.gap_le delta
  have hr := DetuningGap.gap_relation delta
  refine ⟨delta,?_,?_⟩ <;> nlinarith

end PMAction.RestPhaseBridge
