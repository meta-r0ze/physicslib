import E8Action.WallCoin
import ParticleSubstrate.SpinRootFamily
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# What reversal at rest does and does not force

Rest means a nonzero eigenvector of the existing homogeneous symbol with
all lattice-character phases equal to one. Reversal below is the existing
linear Pin implementer, not a new antiunitary time-reversal law.

The beta modules and the outer wall doubling are different factors.
PinAction.reversal anticommutes with beta. Thus a reversal eigenvector
has both beta components (the upstream form of CatalogueSpin.reversal_exchanges).
The canonical graded reversal also exchanges the outer walls. A nonzero
reversal eigenvector has both outer-wall components. Neither conclusion
forces a nonzero crossing rate or rest phase.

For the explicit wallFamily with identity on-site coin, the rest angle is
(6*a0+6*a1+12*a2)*t. Invariance of the scalar rates under reversal, a separate
condition from ReversalCompatible on links, gives a0=a1 and angle rate
12*(a0+a2). General Family rest matrices remain ordered matrix products.
Zero vacuum-relative phase does not force zero rates: signed cancellation
and positive 2*pi wrapping are counterexamples with vacuum eigenvalue one.
An arbitrary on-site coin also prevents a universal claim that nonzero
root rates are necessary for a nonzero rest phase.

At zero root rates, every momentum symbol is the same on-site coin and
there is no spatial transport. With identity coin it is the identity walk.
A single chiral component at nontrivial momentum is then stationary, not
proved moving. A physical kinetic/crossing split, vacuum and mode admission
are not settled here. No mass or occupancy law is inferred from symmetry alone.
-/
noncomputable section
namespace ParticleSubstrate.RestReversal
open Matrix E8Action E8Action.ConcreteFermion SpinRootFamily
open scoped Kronecker

/-- A zero-momentum eigenvector of the existing homogeneous symbol. -/
def IsRestState (F : Family) (rate : Root → ℝ) (coin : ℝ → Mat) (t : ℝ)
    (z : ℂ) (v : Sites → ℂ) : Prop :=
  Module.End.HasEigenvector (symbol F (fun _ => 1) (fun _ => by simp) rate coin t).mulVecLin z v

private theorem rest_iff (F : Family) (rate : Root → ℝ) (coin : ℝ → Mat)
    (t : ℝ) (z : ℂ) (v : Sites → ℂ) :
    IsRestState F rate coin t z v ↔ v ≠ 0 ∧
      symbol F (fun _ => 1) (fun _ => by simp) rate coin t *ᵥ v = z • v := by
  change (_ ∧ v ≠ 0) ↔ _
  rw [Module.End.mem_eigenspace_iff]
  exact and_comm

def HasReversalPhase (v : Sites → ℂ) : Prop :=
  ∃ z : ℂ, z*star z = 1 ∧ reversalMatrix *ᵥ v = z • v

def BothBeta (v : Sites → ℂ) : Prop :=
  DomainWallSpectrum.plus WallCoin.beta8 *ᵥ v ≠ 0 ∧
  DomainWallSpectrum.minus WallCoin.beta8 *ᵥ v ≠ 0

def BothOuter (v : Sites → ℂ) : Prop :=
  (fun i => v (.inl i)) ≠ 0 ∧ (fun i => v (.inr i)) ≠ 0

/-- The existing four-spinor beta exchange with graded outer-wall exchange. -/
theorem reversal_beta : reversalMatrix * WallCoin.beta8 =
    -(WallCoin.beta8 * reversalMatrix) := by
  change fromBlocks 0 PinAction.reversal PinAction.reversal 0 * fromBlocks beta 0 0 beta = _
  simp [WallCoin.beta8,reversalMatrix,E8Action.WallRest.gradedUnitary,E8Action.WallRest.gradedMatrix,fromBlocks_multiply,
    PinAction.reversal_relations.2.2.1]
  ext i j; cases i <;> cases j <;> simp

theorem no_single_beta (v : Sites → ℂ) (hv : v ≠ 0) (hr : HasReversalPhase v)
    (s : Bool) : ¬ WallCoin.beta8 *ᵥ v = (if s then (-1 : ℂ) else 1) • v := by
  rintro hb
  obtain ⟨z,hz,he⟩ := hr
  have hzn : z ≠ 0 := by intro h; rw [h,zero_mul] at hz; exact zero_ne_one hz
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  have h := congrArg (fun A : Mat => A *ᵥ v) reversal_beta
  simp only [← Matrix.mulVec_mulVec,Matrix.neg_mulVec,he,hb,Matrix.mulVec_smul] at h
  have hc := congrFun h i
  have heq : z*v i = 0 := by
    cases s
    · simp only [Bool.false_eq_true,ite_false,one_smul,Pi.neg_apply,Pi.smul_apply,smul_eq_mul] at hc
      linear_combination (1/2 : ℂ)*hc
    · simp only [ite_true,neg_one_smul,Pi.neg_apply,Pi.smul_apply,smul_eq_mul] at hc
      linear_combination (-1/2 : ℂ)*hc
  exact mul_ne_zero hzn hi heq

theorem reversal_both_beta (v : Sites → ℂ) (hv : v ≠ 0) (hr : HasReversalPhase v) : BothBeta v := by
  constructor
  · intro h
    have hh := congrArg (fun w : Sites → ℂ => (2 : ℝ) • w) h
    have hs : v + WallCoin.beta8 *ᵥ v = 0 := by
      simpa [DomainWallSpectrum.plus,Matrix.smul_mulVec,Matrix.add_mulVec,smul_smul] using hh
    apply no_single_beta v hv hr true
    simp only [ite_true,neg_one_smul]
    exact eq_neg_of_add_eq_zero_left (by simpa only [add_comm] using hs)
  · intro h
    have hh := congrArg (fun w : Sites → ℂ => (2 : ℝ) • w) h
    have hs : v - WallCoin.beta8 *ᵥ v = 0 := by
      simpa [DomainWallSpectrum.minus,Matrix.smul_mulVec,Matrix.sub_mulVec,smul_smul] using hh
    apply no_single_beta v hv hr false
    simp only [Bool.false_eq_true,ite_false,one_smul]
    exact (sub_eq_zero.mp hs).symm

theorem rest_reversal_both_beta (F : Family) (rate : Root → ℝ) (coin : ℝ → Mat)
    (t : ℝ) (z : ℂ) (v : Sites → ℂ)
    (hv : IsRestState F rate coin t z v) (hr : HasReversalPhase v) : BothBeta v :=
  reversal_both_beta v ((rest_iff F rate coin t z v).mp hv).1 hr

/-- A fixed reversal eigenvector in the existing four-spinor representation. -/
def spinWitness : Fin 4 → ℂ := ![1,0,Complex.I,0]

def bothWitness : Sites → ℂ := wallPlus spinWitness

private theorem spin_witness_reversal : PinAction.reversal *ᵥ spinWitness = spinWitness := by
  ext i; fin_cases i <;>
    norm_num [spinWitness,PinAction.reversal,beta,gamma,Matrix.mulVec,Matrix.mul_apply,
      dotProduct,Fin.sum_univ_four,Complex.I_sq]

private theorem both_witness_ne : bothWitness ≠ 0 := by
  intro h; have hh := congrFun h (.inl 0); norm_num [bothWitness,wallPlus,spinWitness] at hh

private theorem both_witness_reversal : HasReversalPhase bothWitness := by
  refine ⟨1,by simp,?_⟩
  change fromBlocks 0 PinAction.reversal PinAction.reversal 0 *ᵥ Sum.elim spinWitness spinWitness = _
  simp [fromBlocks_mulVec,spin_witness_reversal,bothWitness,wallPlus]

private theorem both_witness_outer : BothOuter bothWitness := by
  constructor <;> intro h
  all_goals have hh := congrFun h 0; norm_num [bothWitness,wallPlus,spinWitness] at hh

/-- Graded reversal exchanges outer walls: no nonzero reversal eigenstate
can live in only one outer summand. This needs no eigenvalue of the walk. -/
theorem reversal_both_outer (v : Sites → ℂ) (hv : v ≠ 0)
    (hr : HasReversalPhase v) : BothOuter v := by
  obtain ⟨z,hz,he⟩ := hr
  have hn : z ≠ 0 := by intro h; simp [h] at hz
  have hl := congrArg (fun w : Sites → ℂ => fun i => w (.inl i)) he
  have hr := congrArg (fun w : Sites → ℂ => fun i => w (.inr i)) he
  simp only [reversalMatrix, E8Action.WallRest.gradedUnitary, E8Action.WallRest.gradedMatrix,
    ite_true, fromBlocks_mulVec, zero_mulVec, zero_add, add_zero, Sum.elim_inl,
    Sum.elim_inr] at hl hr
  constructor
  · intro h
    change v ∘ Sum.inl = 0 at h
    have hzv : (fun i => v (.inr i)) = 0 := by
      ext i
      have hh := congrFun hr i
      simpa [h, hn] using hh
    apply hv
    ext (i|i)
    · exact congrFun h i
    · exact congrFun hzv i
  · intro h
    change v ∘ Sum.inr = 0 at h
    have hzv : (fun i => v (.inl i)) = 0 := by
      ext i
      have hh := congrFun hl i
      simpa [h, hn] using hh
    apply hv
    ext (i|i)
    · exact congrFun hzv i
    · exact congrFun h i

theorem rest_reversal_both_outer (F : Family) (rate : Root → ℝ) (coin : ℝ → Mat)
    (t : ℝ) (z : ℂ) (v : Sites → ℂ)
    (hv : IsRestState F rate coin t z v) (hr : HasReversalPhase v) : BothOuter v :=
  reversal_both_outer v ((rest_iff F rate coin t z v).mp hv).1 hr

/-- This is the explicit wall member's rate, not a scalar formula for every Family. -/
abbrev rateTotal (a : Fin 3 → ℝ) : ℝ := 6*a 0+6*a 1+12*a 2

theorem wall_phase (a : Fin 3 → ℝ) (t : ℝ) (v : Fin 4 → ℂ) :
    symbol wallFamily (fun _ => 1) (fun _ => by simp)
      (fun r => a (AlignedRootWalk.rootKind r)) (fun _ => 1) t *ᵥ wallPlus v =
      Complex.exp (((rateTotal a*t : ℝ) : ℂ)*Complex.I) • wallPlus v := by
  rw [wall_rest_eigenphase,rate_sum]

/-- ReversalCompatible constrains links. Scalar-rate invariance is an additional equation. -/
theorem invariant_rate_total (a : Fin 3 → ℝ)
    (h : ∀ r, a (AlignedRootWalk.rootKind (negative r)) = a (AlignedRootWalk.rootKind r)) :
    a 0=a 1 ∧ rateTotal a=12*(a 0+a 2) := by
  have he := (reversal_rates a).mp h
  refine ⟨he,?_⟩
  dsimp [rateTotal]; rw [← he]; ring

theorem wall_relative_phase (a : Fin 3 → ℝ) (t : ℝ) :
    AlignedRestPhase.eigenphase (Complex.exp (((rateTotal a*t : ℝ) : ℂ)*Complex.I)*star (1 : ℂ)) =
      TwoStreamDispersion.restPhase (rateTotal a*t) := by
  simp [AlignedRestPhase.eigenphase,TwoStreamDispersion.restPhase,Complex.exp_re]

def cancelRates : Fin 3 → ℝ := ![1,1,-1]
def wrapRates : Fin 3 → ℝ := fun _ => Real.pi/12

private theorem cancel_sum : rateTotal cancelRates = 0 := by norm_num [rateTotal,cancelRates]
private theorem wrap_sum : rateTotal wrapRates = 2*Real.pi := by dsimp [rateTotal,wrapRates]; ring

private theorem identity_rest (a : Fin 3 → ℝ)
    (h : rateTotal a = 0 ∨ rateTotal a = 2*Real.pi) :
    symbol wallFamily (fun _ => 1) (fun _ => by simp)
      (fun r => a (AlignedRootWalk.rootKind r)) (fun _ => 1) 1 = 1 := by
  rw [wall_rest,rate_sum]
  change LocalUnitary.rotation wallInvolution (rateTotal a*1) = 1
  rcases h with h | h <;> rw [h]
  all_goals simp [LocalUnitary.rotation,Real.cos_two_pi,Real.sin_two_pi]

/-- Signed cancellation: both beta and outer walls, reversal symmetry, nonzero rates, zero phase. -/
theorem cancellation_counterexample :
    ReversalCompatible wallFamily ∧
    (∀ r, cancelRates (AlignedRootWalk.rootKind (negative r)) = cancelRates (AlignedRootWalk.rootKind r)) ∧
    cancelRates 0 ≠ 0 ∧
    IsRestState wallFamily (fun r => cancelRates (AlignedRootWalk.rootKind r)) (fun _ => 1) 1 1 bothWitness ∧
    HasReversalPhase bothWitness ∧ BothBeta bothWitness ∧ BothOuter bothWitness ∧
    AlignedRestPhase.eigenphase ((1 : ℂ)*star (1 : ℂ)) = 0 := by
  refine ⟨wallFamily_reversal,(reversal_rates _).mpr (by norm_num [cancelRates]),
    by norm_num [cancelRates],?_,both_witness_reversal,
    reversal_both_beta _ both_witness_ne both_witness_reversal,both_witness_outer,by simp [AlignedRestPhase.eigenphase]⟩
  apply (rest_iff _ _ _ _ _ _).mpr
  refine ⟨both_witness_ne,?_⟩
  rw [identity_rest cancelRates (Or.inl cancel_sum)]
  simp

/-- Phase wrapping refutes the same implication even when every rate is strictly positive. -/
theorem positive_wrapping_counterexample :
    ReversalCompatible wallFamily ∧
    (∀ r, wrapRates (AlignedRootWalk.rootKind (negative r)) = wrapRates (AlignedRootWalk.rootKind r)) ∧
    (∀ i, 0 < wrapRates i) ∧
    IsRestState wallFamily (fun r => wrapRates (AlignedRootWalk.rootKind r)) (fun _ => 1) 1 1 bothWitness ∧
    HasReversalPhase bothWitness ∧ BothBeta bothWitness ∧ BothOuter bothWitness ∧
    AlignedRestPhase.eigenphase ((1 : ℂ)*star (1 : ℂ)) = 0 := by
  refine ⟨wallFamily_reversal,(reversal_rates _).mpr rfl,
    fun _ => by dsimp [wrapRates]; positivity,?_,both_witness_reversal,
    reversal_both_beta _ both_witness_ne both_witness_reversal,both_witness_outer,by simp [AlignedRestPhase.eigenphase]⟩
  apply (rest_iff _ _ _ _ _ _).mpr
  refine ⟨both_witness_ne,?_⟩
  rw [identity_rest wrapRates (Or.inr wrap_sum)]
  simp

/-- With the identity coin and reference 1, a nonzero phase needs a nonzero total rate.
The converse fails, as the wrapping counterexample shows. -/
theorem nonzero_phase_needs_total (a : Fin 3 → ℝ) (t : ℝ)
    (h : TwoStreamDispersion.restPhase (rateTotal a*t) ≠ 0) : rateTotal a ≠ 0 := by
  intro hz
  simp [hz,TwoStreamDispersion.restPhase] at h

/-- All zero root rates leave only the supplied on-site coin, at every momentum. -/
theorem symbol_zero_rates (F : Family) (phase : Root → ℂ) (hp : ∀ r, phase r*star (phase r)=1)
    (coin : ℝ → Mat) (t : ℝ) : symbol F phase hp (fun _ => 0) coin t = coin t := by
  simp [symbol,RootLinkSymbol.symbol,AlignedWalk.tick,AlignedWalk.word,AlignedWalk.rotate,
    ConfinedCarrier.axisStep]

/-- Zero root rates cannot transport amplitude between distinct lattice sites. -/
theorem walk_zero_rates (F : Family) (q : ℕ) [NeZero q] (coin : ℝ → Mat) (t : ℝ) :
    SpinRootFamily.walk F q (fun _ => 0) coin t =
      (1 : Matrix (AlignedRootWalk.Site q) (AlignedRootWalk.Site q) ℂ) ⊗ₖ coin t := by
  simp [SpinRootFamily.walk,AlignedRootWalk.walk,AlignedWalk.tick,AlignedWalk.word,AlignedWalk.rotate,
    ConfinedCarrier.axisStep]

theorem zero_rates_no_transport (F : Family) (q : ℕ) [NeZero q] (coin : ℝ → Mat) (t : ℝ)
    (x y : AlignedRootWalk.Site q) (hxy : x ≠ y) (i j : Sites) :
    SpinRootFamily.walk F q (fun _ => 0) coin t (x,i) (y,j) = 0 := by
  rw [walk_zero_rates]
  simp [hxy]

theorem zero_rates_identity_walk (F : Family) (q : ℕ) [NeZero q] (t : ℝ) :
    SpinRootFamily.walk F q (fun _ => 0) (fun _ => 1) t = 1 := by
  rw [walk_zero_rates,Matrix.one_kronecker_one]

/-- The existing wall involution can also be supplied by the on-site path. -/
private theorem negative_wall_unitary : (-wallInvolution : Mat) ∈ unitary Mat := by
  have hh : wallInvolutionᴴ = wallInvolution := by
    simp [wallInvolution,conjTranspose_add,add_comm]
  constructor
  · change (-wallInvolution)ᴴ * (-wallInvolution) = 1
    rw [conjTranspose_neg,hh,neg_mul_neg,wallInvolution_square]
  · change (-wallInvolution) * (-wallInvolution)ᴴ = 1
    rw [conjTranspose_neg,hh,neg_mul_neg,wallInvolution_square]

def minusWitness : Sites → ℂ := Sum.elim spinWitness (-spinWitness)

private theorem minus_witness_ne : minusWitness ≠ 0 := by
  intro h; have hh := congrFun h (.inl 0); norm_num [minusWitness,spinWitness] at hh

/-- A free on-site path invalidates necessity of ROOT rates. The same coin has a
nonzero vacuum vector with eigenvalue one, so the relative phase is genuine.
The on-site coin itself supplies wall mixing; it is not zero total dynamics. -/
theorem on_site_phase_counterexample :
    (-wallInvolution : Mat) ∈ unitary Mat ∧
    IsRestState wallFamily (fun _ => 0) (fun _ => -wallInvolution) 1 (-1) bothWitness ∧
    IsRestState wallFamily (fun _ => 0) (fun _ => -wallInvolution) 1 1 minusWitness ∧
    HasReversalPhase bothWitness ∧ BothBeta bothWitness ∧ BothOuter bothWitness ∧
    AlignedRestPhase.eigenphase ((-1 : ℂ)*star (1 : ℂ)) = Real.pi := by
  refine ⟨negative_wall_unitary,?_,?_,both_witness_reversal,
    reversal_both_beta _ both_witness_ne both_witness_reversal,both_witness_outer,
    by simp [AlignedRestPhase.eigenphase]⟩
  · apply (rest_iff _ _ _ _ _ _).mpr
    refine ⟨both_witness_ne,?_⟩
    rw [symbol_zero_rates,Matrix.neg_mulVec]
    simp [bothWitness,wallPlus_eigen]
  · apply (rest_iff _ _ _ _ _ _).mpr
    refine ⟨minus_witness_ne,?_⟩
    rw [symbol_zero_rates,Matrix.neg_mulVec]
    simp [wallInvolution_blocks,minusWitness,fromBlocks_mulVec]
    ext i; cases i <;> simp

/-- Link reversal compatibility alone does not impose scalar-rate invariance. -/
theorem link_reversal_does_not_fix_rates :
    ReversalCompatible wallFamily ∧
    ¬ (∀ r, (![1,0,0] : Fin 3 → ℝ) (AlignedRootWalk.rootKind (negative r)) =
      (![1,0,0] : Fin 3 → ℝ) (AlignedRootWalk.rootKind r)) := by
  refine ⟨wallFamily_reversal,?_⟩
  rw [reversal_rates]
  norm_num

theorem nonzero_phase_needs_some_rate (a : Fin 3 → ℝ) (t : ℝ)
    (h : TwoStreamDispersion.restPhase (rateTotal a*t) ≠ 0) : ∃ i, a i ≠ 0 := by
  by_contra hn
  push Not at hn
  apply nonzero_phase_needs_total a t h
  simp [rateTotal,hn]

/-- A genuine nontrivial lattice character, not an arbitrary list of root phases. -/
def momentumCharacter (z : E8Action.ClockRing.V) : ℂ :=
  Complex.exp ((((Real.pi/2*(z 0 : ℝ)) : ℝ) : ℂ)*Complex.I)

theorem momentum_character_add (x y : E8Action.ClockRing.V) :
    momentumCharacter (x+y) = momentumCharacter x*momentumCharacter y := by
  unfold momentumCharacter
  rw [← Complex.exp_add]
  congr 1
  simp only [Pi.add_apply,Int.cast_add,Complex.ofReal_mul,Complex.ofReal_add]
  ring

theorem momentum_character_unit (z : E8Action.ClockRing.V) :
    momentumCharacter z*star (momentumCharacter z) = 1 := by
  unfold momentumCharacter
  rw [RCLike.star_def,← Complex.exp_conj,← Complex.exp_add]
  have h : (((Real.pi/2*(z 0 : ℝ) : ℝ) : ℂ)*Complex.I) +
      starRingEnd ℂ ((((Real.pi/2*(z 0 : ℝ)) : ℝ) : ℂ)*Complex.I) = 0 := by
    simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
    ring
  rw [h,Complex.exp_zero]

theorem momentum_nontrivial_on_roots : ∃ r : Root, momentumCharacter r.val ≠ 1 := by
  obtain ⟨r,hr⟩ : ∃ r : Root, r.val 0 = 2 := by decide +kernel
  refine ⟨r,?_⟩
  have h : momentumCharacter r.val = -1 := by
    unfold momentumCharacter
    rw [hr]
    norm_num [show Real.pi/2*(2 : ℝ) = Real.pi by ring,Complex.exp_pi_mul_I]
  rw [h]
  norm_num

def chiralWitness : Sites → ℂ := Sum.elim (![1,0,0,0] : Fin 4 → ℂ) (fun _ => 0)

def betaWitness : Sites → ℂ := Sum.elim (![1,0,1,0] : Fin 4 → ℂ) (fun _ => 0)

private theorem chiral_witness_ne : chiralWitness ≠ 0 := by
  intro h; have hh := congrFun h (.inl 0); norm_num [chiralWitness] at hh

private theorem beta_witness_ne : betaWitness ≠ 0 := by
  intro h; have hh := congrFun h (.inl 0); norm_num [betaWitness] at hh

/-- Nonzero momentum and a single beta component do not ensure motion.
Every tick of the full zero-rate identity-coin walk is the identity. -/
theorem nonzero_momentum_single_beta_stationary :
    (∃ r : Root, momentumCharacter r.val ≠ 1) ∧ betaWitness ≠ 0 ∧
    WallCoin.beta8 *ᵥ betaWitness = betaWitness ∧
    symbol wallFamily (fun r => momentumCharacter r.val)
      (fun r => momentum_character_unit r.val) (fun _ => 0) (fun _ => 1) 1 *ᵥ betaWitness = betaWitness ∧
    (∀ (q : ℕ) [NeZero q], SpinRootFamily.walk wallFamily q (fun _ => 0) (fun _ => 1) 1 = 1) := by
  refine ⟨momentum_nontrivial_on_roots,beta_witness_ne,?_,?_,?_⟩
  · ext i; cases i with
    | inl i => fin_cases i <;> norm_num [WallCoin.beta8,betaWitness,beta,fromBlocks_mulVec,mulVec,dotProduct,Fin.sum_univ_four]
    | inr i => fin_cases i <;> norm_num [WallCoin.beta8,betaWitness,beta,fromBlocks_mulVec,mulVec,dotProduct,Fin.sum_univ_four]
  · rw [wall_zero_rates]; simp
  · intro q hq; exact zero_rates_identity_walk wallFamily q 1

/-- Chirality uses gamma, not beta. The single-chiral nonzero-momentum eigenvector
also exists at zero rates, but has flat phase and no spatial transport. -/
theorem nonzero_momentum_chiral_stationary :
    chiralWitness ≠ 0 ∧
    gamma *ᵥ (fun i => chiralWitness (.inl i)) = (fun i => chiralWitness (.inl i)) ∧
    (fun i => chiralWitness (.inr i)) = 0 ∧
    symbol wallFamily (fun r => momentumCharacter r.val)
      (fun r => momentum_character_unit r.val) (fun _ => 0) (fun _ => 1) 1 *ᵥ chiralWitness = chiralWitness := by
  refine ⟨chiral_witness_ne,?_,rfl,?_⟩
  · ext i; fin_cases i <;> norm_num [chiralWitness,gamma,mulVec,dotProduct,Fin.sum_univ_four]
  · rw [wall_zero_rates]; simp

end ParticleSubstrate.RestReversal
